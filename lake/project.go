package lake

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"path"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
)

var (
	validPkgName = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_-]*$`)
	validLibName = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z][A-Za-z0-9_]*)*$`)
	validRelease = regexp.MustCompile(`^v4\.[0-9]+\.[0-9]+(-rc[0-9]+)?$`)
)

// Dependency declares a local Lake package dependency (`[[require]]`) so a
// generated package can import prebuilt modules without recompiling them.
type Dependency struct {
	Name string
	Path string
}

// Project describes a minimal, deterministic Lake package consisting of a
// pinned lean-toolchain, a lakefile.toml, and relative Lean source files.
type Project struct {
	Name           string
	Release        string
	Libraries      []string
	DefaultTargets []string
	Requires       []Dependency
	// Files maps clean, relative slash-separated paths (e.g. "Spec.lean",
	// "Proof/Basic.lean") to UTF-8 file contents.
	Files map[string]string
}

// ToolchainFile returns the contents of lean-toolchain for p.
func (p Project) ToolchainFile() (string, error) {
	if !validRelease.MatchString(p.Release) {
		return "", fmt.Errorf("invalid Lean release %q", p.Release)
	}
	return "leanprover/lean4:" + p.Release + "\n", nil
}

// Lakefile renders a deterministic lakefile.toml for p.
func (p Project) Lakefile() (string, error) {
	if !validPkgName.MatchString(p.Name) {
		return "", fmt.Errorf("invalid Lake package name %q", p.Name)
	}
	if len(p.Libraries) == 0 {
		return "", fmt.Errorf("project %q must declare at least one library", p.Name)
	}
	libs := make([]string, 0, len(p.Libraries))
	seenLib := make(map[string]bool, len(p.Libraries))
	for _, lib := range p.Libraries {
		if !validLibName.MatchString(lib) {
			return "", fmt.Errorf("invalid Lean library name %q", lib)
		}
		if !seenLib[lib] {
			seenLib[lib] = true
			libs = append(libs, lib)
		}
	}
	targets := p.DefaultTargets
	if len(targets) == 0 {
		targets = libs
	}
	for _, tgt := range targets {
		if !validLibName.MatchString(tgt) {
			return "", fmt.Errorf("invalid default target %q", tgt)
		}
	}

	var b strings.Builder
	fmt.Fprintf(&b, "name = %q\n", p.Name)
	b.WriteString("defaultTargets = [")
	for i, tgt := range targets {
		if i > 0 {
			b.WriteString(", ")
		}
		fmt.Fprintf(&b, "%q", tgt)
	}
	b.WriteString("]\n")
	for _, lib := range libs {
		b.WriteString("\n[[lean_lib]]\n")
		fmt.Fprintf(&b, "name = %q\n", lib)
	}
	for _, req := range p.Requires {
		if !validPkgName.MatchString(req.Name) {
			return "", fmt.Errorf("invalid dependency package name %q", req.Name)
		}
		if req.Path == "" || strings.ContainsRune(req.Path, '\x00') {
			return "", fmt.Errorf("invalid dependency path for %q", req.Name)
		}
		b.WriteString("\n[[require]]\n")
		fmt.Fprintf(&b, "name = %q\n", req.Name)
		fmt.Fprintf(&b, "path = %q\n", filepath.ToSlash(req.Path))
	}
	return b.String(), nil
}

// FilesMap returns the complete set of files that make up p, including
// lean-toolchain and lakefile.toml.
func (p Project) FilesMap() (map[string]string, error) {
	tc, err := p.ToolchainFile()
	if err != nil {
		return nil, err
	}
	lf, err := p.Lakefile()
	if err != nil {
		return nil, err
	}
	out := make(map[string]string, len(p.Files)+2)
	out["lean-toolchain"] = tc
	out["lakefile.toml"] = lf
	for rel, content := range p.Files {
		clean, err := validateRelPath(rel)
		if err != nil {
			return nil, err
		}
		if clean == "lean-toolchain" || clean == "lakefile.toml" {
			return nil, fmt.Errorf("project Files must not override %s", clean)
		}
		if _, dup := out[clean]; dup {
			return nil, fmt.Errorf("duplicate project file %q", clean)
		}
		out[clean] = content
	}
	return out, nil
}

// Digest returns a deterministic SHA-256 hex digest over all materialized
// files in p (lean-toolchain, lakefile.toml, and every source file).
func (p Project) Digest() (string, error) {
	files, err := p.FilesMap()
	if err != nil {
		return "", err
	}
	return HashFileMap(files), nil
}

// Materialize writes all files of p into existing or new directory dir and
// returns p's deterministic input digest.
func (p Project) Materialize(dir string) (string, error) {
	files, err := p.FilesMap()
	if err != nil {
		return "", err
	}
	if err := os.MkdirAll(dir, 0755); err != nil {
		return "", fmt.Errorf("create project dir %s: %w", dir, err)
	}
	if err := writeFileMap(dir, files, 0600); err != nil {
		return "", err
	}
	return HashFileMap(files), nil
}

// Export creates a brand-new directory dest (failing if dest already exists)
// and writes only the source files of p for independent replay via `lake build`.
func (p Project) Export(dest string) (string, error) {
	files, err := p.FilesMap()
	if err != nil {
		return "", err
	}
	if err := os.Mkdir(dest, 0755); err != nil {
		return "", fmt.Errorf("create export dir %s: %w", dest, err)
	}
	if err := writeFileMap(dest, files, 0644); err != nil {
		return "", err
	}
	return HashFileMap(files), nil
}

// HashFileMap computes a deterministic SHA-256 hex digest over a map of
// relative file paths to contents.
func HashFileMap(files map[string]string) string {
	keys := make([]string, 0, len(files))
	for k := range files {
		keys = append(keys, k)
	}
	slices.Sort(keys)
	h := sha256.New()
	for _, k := range keys {
		v := files[k]
		fmt.Fprintf(h, "%d:%s\n%d:%s\n", len(k), k, len(v), v)
	}
	return hex.EncodeToString(h.Sum(nil))
}

// HashFiles computes a deterministic SHA-256 hex digest of the listed relative
// files under dir.
func HashFiles(dir string, relPaths []string) (string, error) {
	files := make(map[string]string, len(relPaths))
	for _, rel := range relPaths {
		clean, err := validateRelPath(rel)
		if err != nil {
			return "", err
		}
		b, err := os.ReadFile(filepath.Join(dir, filepath.FromSlash(clean)))
		if err != nil {
			return "", fmt.Errorf("read %s: %w", clean, err)
		}
		files[clean] = string(b)
	}
	return HashFileMap(files), nil
}

func writeFileMap(dir string, files map[string]string, perm os.FileMode) error {
	keys := make([]string, 0, len(files))
	for k := range files {
		keys = append(keys, k)
	}
	slices.Sort(keys)
	for _, k := range keys {
		dst := filepath.Join(dir, filepath.FromSlash(k))
		if err := os.MkdirAll(filepath.Dir(dst), 0755); err != nil {
			return fmt.Errorf("mkdir for %s: %w", k, err)
		}
		if err := os.WriteFile(dst, []byte(files[k]), perm); err != nil {
			return fmt.Errorf("write %s: %w", k, err)
		}
	}
	return nil
}

func validateRelPath(rel string) (string, error) {
	if rel == "" || strings.ContainsRune(rel, '\x00') || strings.ContainsRune(rel, '\\') {
		return "", fmt.Errorf("invalid project path %q", rel)
	}
	if strings.HasPrefix(rel, "/") {
		return "", fmt.Errorf("project path must be relative: %q", rel)
	}
	clean := path.Clean(rel)
	if clean == "." || clean == ".." || strings.HasPrefix(clean, "../") {
		return "", fmt.Errorf("project path escapes root: %q", rel)
	}
	return clean, nil
}
