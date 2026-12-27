package batchinspect

import (
	"context"
	"crypto/sha256"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"slices"
	"strings"
)

type ctxReader struct {
	ctx context.Context
	r   io.Reader
}

func (c ctxReader) Read(p []byte) (int, error) {
	if err := c.ctx.Err(); err != nil {
		return 0, err
	}
	return c.r.Read(p)
}

// BuildDigest computes the SHA-256 digest of project-local build artifacts and
// Lake configuration under root, matching environment's buildDigest exactly.
func BuildDigest(ctx context.Context, root string) ([32]byte, error) {
	scan, err := scanInputs(ctx, root, false)
	if err != nil {
		return [32]byte{}, err
	}
	return scan.buildDigest, nil
}

type inputScan struct {
	realRoot    string
	buildDigest [32]byte
	srcDigest   [32]byte
	leanFiles   []string
	leanSet     map[string]struct{}
	leanByBase  map[string][]string
	oleanByPkg  map[string]map[string]string // pkgPrefix -> modPath -> relPath
}

func scanInputs(ctx context.Context, root string, checkSources bool) (*inputScan, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	realRoot, err := filepath.EvalSymlinks(root)
	if err != nil {
		return nil, err
	}

	var buildFiles []string
	var leanFiles []string
	var oleanByPkg map[string]map[string]string
	if checkSources {
		oleanByPkg = make(map[string]map[string]string)
	}

	err = filepath.WalkDir(realRoot, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if err := ctx.Err(); err != nil {
			return err
		}
		name := d.Name()
		if d.IsDir() {
			if name == ".git" {
				return filepath.SkipDir
			}
			return nil
		}

		isBuildInput := false
		switch {
		case name == "lean-toolchain", name == "lakefile.toml", name == "lakefile.lean", name == "lake-manifest.json":
			isBuildInput = true
		case strings.HasSuffix(name, ".olean"), strings.HasSuffix(name, ".olean.private"), strings.HasSuffix(name, ".olean.server"), strings.HasSuffix(name, ".ir"):
			isBuildInput = true
		}

		if isBuildInput {
			if !d.Type().IsRegular() {
				return fmt.Errorf("expected regular build input %s", p)
			}
			rel, err := filepath.Rel(realRoot, p)
			if err != nil {
				return err
			}
			slash := filepath.ToSlash(rel)
			buildFiles = append(buildFiles, slash)
			if checkSources && strings.HasSuffix(name, ".olean") {
				if pkg, modPath, ok := splitOLeanRel(slash); ok {
					m := oleanByPkg[pkg]
					if m == nil {
						m = make(map[string]string)
						oleanByPkg[pkg] = m
					}
					m[modPath] = slash
				}
			}
			return nil
		}

		if checkSources && strings.HasSuffix(name, ".lean") {
			rel, err := filepath.Rel(realRoot, p)
			if err != nil {
				return err
			}
			slash := filepath.ToSlash(rel)
			if strings.HasPrefix(slash, ".lake/build/") || strings.Contains(slash, "/.lake/build/") {
				return nil
			}
			if !d.Type().IsRegular() {
				return fmt.Errorf("expected regular source file %s", p)
			}
			leanFiles = append(leanFiles, slash)
		}
		return nil
	})
	if err != nil {
		return nil, err
	}

	buildSum, err := hashFileList(ctx, realRoot, buildFiles)
	if err != nil {
		return nil, err
	}

	scan := &inputScan{
		realRoot:    realRoot,
		buildDigest: buildSum,
		oleanByPkg:  oleanByPkg,
	}

	if checkSources {
		srcSum, err := hashFileList(ctx, realRoot, leanFiles)
		if err != nil {
			return nil, err
		}
		scan.srcDigest = srcSum
		scan.leanFiles = leanFiles
		scan.leanSet = make(map[string]struct{}, len(leanFiles))
		scan.leanByBase = make(map[string][]string, len(leanFiles))
		for _, lf := range leanFiles {
			scan.leanSet[lf] = struct{}{}
			base := path.Base(lf)
			scan.leanByBase[base] = append(scan.leanByBase[base], lf)
		}
	}

	return scan, nil
}

func hashFileList(ctx context.Context, realRoot string, files []string) ([32]byte, error) {
	slices.Sort(files)
	h := sha256.New()
	sum := sha256.New()
	buf := make([]byte, 64<<10)
	for _, name := range files {
		if err := ctx.Err(); err != nil {
			return [32]byte{}, err
		}
		f, err := os.Open(filepath.Join(realRoot, filepath.FromSlash(name)))
		if err != nil {
			return [32]byte{}, err
		}
		sum.Reset()
		// ctxReader hides File.WriteTo so CopyBuffer reuses buf across files
		// while checking cancellation on each chunk.
		_, err = io.CopyBuffer(sum, ctxReader{ctx: ctx, r: f}, buf)
		f.Close()
		if err != nil {
			return [32]byte{}, err
		}
		fmt.Fprintf(h, "%q %x\n", name, sum.Sum(nil))
	}
	return [32]byte(h.Sum(nil)), ctx.Err()
}

func splitOLeanRel(rel string) (pkgPrefix, modPath string, ok bool) {
	if !strings.HasSuffix(rel, ".olean") {
		return "", "", false
	}
	for _, marker := range []string{"/.lake/build/lib/lean/", "/.lake/build/lib/"} {
		if prefix, rest, found := strings.Cut(rel, marker); found {
			return prefix, strings.TrimSuffix(rest, ".olean"), true
		}
	}
	for _, prefix := range []string{".lake/build/lib/lean/", ".lake/build/lib/"} {
		if rest, found := strings.CutPrefix(rel, prefix); found {
			return "", strings.TrimSuffix(rest, ".olean"), true
		}
	}
	return "", "", false
}

// checkStaleBuilt verifies that no tracked .lean source file is newer than its
// corresponding built .olean artifact.
func (s *inputScan) checkStaleBuilt(ctx context.Context) error {
	if len(s.leanFiles) == 0 {
		return nil
	}
	for pkg, mods := range s.oleanByPkg {
		for modPath, oleanRel := range mods {
			if err := ctx.Err(); err != nil {
				return err
			}
			leanRel, ok := s.findLeanSource(pkg, modPath)
			if !ok {
				continue
			}
			leanInfo, err := os.Stat(filepath.Join(s.realRoot, filepath.FromSlash(leanRel)))
			if err != nil {
				return err
			}
			oleanInfo, err := os.Stat(filepath.Join(s.realRoot, filepath.FromSlash(oleanRel)))
			if err != nil {
				return err
			}
			if leanInfo.ModTime().After(oleanInfo.ModTime()) {
				return fmt.Errorf("%w: %s is newer than %s", ErrStaleBuild, leanRel, oleanRel)
			}
		}
	}
	return nil
}

// checkRequestedModule verifies that if module has a local .lean source file
// in the root package, a corresponding built .olean artifact exists.
func (s *inputScan) checkRequestedModule(module string) error {
	if module == "" {
		return nil
	}
	modPath := strings.ReplaceAll(module, ".", "/")
	leanRel, ok := s.findLeanSource("", modPath)
	if !ok {
		return nil
	}
	if _, built := s.oleanByPkg[""][modPath]; !built {
		return fmt.Errorf("%w: module %s (%s) has no built .olean", ErrStaleBuild, module, leanRel)
	}
	return nil
}

func (s *inputScan) findLeanSource(pkgPrefix, modPath string) (string, bool) {
	relTarget := modPath + ".lean"
	var exact string
	if pkgPrefix == "" {
		exact = relTarget
	} else {
		exact = pkgPrefix + "/" + relTarget
	}
	if _, ok := s.leanSet[exact]; ok {
		return exact, true
	}
	// Support Lake packages with a custom srcDir (e.g. src/Foo/Bar.lean).
	base := path.Base(relTarget)
	suffix := "/" + relTarget
	for _, cand := range s.leanByBase[base] {
		if pkgPrefix == "" {
			if strings.HasPrefix(cand, ".lake/") {
				continue
			}
			if strings.HasSuffix(cand, suffix) {
				return cand, true
			}
		} else {
			prefix := pkgPrefix + "/"
			if !strings.HasPrefix(cand, prefix) {
				continue
			}
			sub := strings.TrimPrefix(cand, prefix)
			if strings.HasPrefix(sub, ".lake/") {
				continue
			}
			if strings.HasSuffix(sub, suffix) {
				return cand, true
			}
		}
	}
	return "", false
}

// Snapshot validates freshness and fingerprints the sources and artifacts
// around a bulk operation. With no requested modules, it selects local builds.
func Snapshot(ctx context.Context, root string, requested []string) (modules []string, build, sources string, err error) {
	s, err := scanInputs(ctx, root, true)
	if err != nil {
		return nil, "", "", err
	}
	if err := s.checkStaleBuilt(ctx); err != nil {
		return nil, "", "", err
	}
	modules = slices.Clone(requested)
	if len(modules) == 0 {
		for m := range s.oleanByPkg[""] {
			modules = append(modules, strings.ReplaceAll(m, "/", "."))
		}
	}
	slices.Sort(modules)
	if len(modules) == 0 {
		return nil, "", "", fmt.Errorf("no local modules built")
	}
	for i, m := range modules {
		if m == "" || (i > 0 && m == modules[i-1]) {
			return nil, "", "", fmt.Errorf("invalid or duplicate module %q", m)
		}
		if err := s.checkRequestedModule(m); err != nil {
			return nil, "", "", err
		}
	}
	return modules, fmt.Sprintf("%x", s.buildDigest), fmt.Sprintf("%x", s.srcDigest), nil
}
