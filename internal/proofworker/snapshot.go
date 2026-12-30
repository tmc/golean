package proofworker

import (
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"slices"
	"strings"

	"github.com/tmc/golean/internal/buildinput"
)

// ErrStaleBuild indicates a tracked .lean source file is newer than its built
// .olean artifact or a requested local module has no built .olean.
var ErrStaleBuild = errors.New("stale or missing Lean build artifacts")

// Snapshot validates build freshness and returns the resolved modules and
// SHA-256 hex digests of project build inputs and Lean source files.
func Snapshot(ctx context.Context, root string, requested []string) (modules []string, buildSHA, sourcesSHA string, err error) {
	if err := ctx.Err(); err != nil {
		return nil, "", "", err
	}
	realRoot, err := filepath.EvalSymlinks(root)
	if err != nil {
		return nil, "", "", err
	}
	buildSum, buildFiles, err := buildinput.Snapshot(ctx, realRoot)
	if err != nil {
		return nil, "", "", err
	}

	oleanByPkg := make(map[string]map[string]string)
	for _, slash := range buildFiles {
		if strings.HasSuffix(slash, ".olean") {
			if pkg, modPath, ok := splitOLeanRel(slash); ok {
				m := oleanByPkg[pkg]
				if m == nil {
					m = make(map[string]string)
					oleanByPkg[pkg] = m
				}
				m[modPath] = slash
			}
		}
	}

	var leanFiles []string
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
		if !strings.HasSuffix(name, ".lean") {
			return nil
		}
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
		return nil
	})
	if err != nil {
		return nil, "", "", err
	}

	slices.Sort(leanFiles)
	srcSum, err := hashFiles(ctx, realRoot, leanFiles)
	if err != nil {
		return nil, "", "", err
	}

	leanSet := make(map[string]struct{}, len(leanFiles))
	leanByBase := make(map[string][]string, len(leanFiles))
	for _, lf := range leanFiles {
		leanSet[lf] = struct{}{}
		base := path.Base(lf)
		leanByBase[base] = append(leanByBase[base], lf)
	}

	for pkg, mods := range oleanByPkg {
		for modPath, oleanRel := range mods {
			if err := ctx.Err(); err != nil {
				return nil, "", "", err
			}
			leanRel, ok := findLeanSource(leanSet, leanByBase, pkg, modPath)
			if !ok {
				continue
			}
			leanInfo, err := os.Stat(filepath.Join(realRoot, filepath.FromSlash(leanRel)))
			if err != nil {
				return nil, "", "", err
			}
			oleanInfo, err := os.Stat(filepath.Join(realRoot, filepath.FromSlash(oleanRel)))
			if err != nil {
				return nil, "", "", err
			}
			if leanInfo.ModTime().After(oleanInfo.ModTime()) {
				return nil, "", "", fmt.Errorf("%w: %s is newer than %s", ErrStaleBuild, leanRel, oleanRel)
			}
		}
	}

	modules = slices.Clone(requested)
	if len(modules) == 0 {
		for m := range oleanByPkg[""] {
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
		modPath := strings.ReplaceAll(m, ".", "/")
		if leanRel, ok := findLeanSource(leanSet, leanByBase, "", modPath); ok {
			if _, built := oleanByPkg[""][modPath]; !built {
				return nil, "", "", fmt.Errorf("%w: module %s (%s) has no built .olean", ErrStaleBuild, m, leanRel)
			}
		}
	}
	return modules, fmt.Sprintf("%x", buildSum), fmt.Sprintf("%x", srcSum), nil
}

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

func hashFiles(ctx context.Context, realRoot string, files []string) ([32]byte, error) {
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

func findLeanSource(leanSet map[string]struct{}, leanByBase map[string][]string, pkgPrefix, modPath string) (string, bool) {
	relTarget := modPath + ".lean"
	var exact string
	if pkgPrefix == "" {
		exact = relTarget
	} else {
		exact = pkgPrefix + "/" + relTarget
	}
	if _, ok := leanSet[exact]; ok {
		return exact, true
	}
	base := path.Base(relTarget)
	suffix := "/" + relTarget
	for _, cand := range leanByBase[base] {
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
