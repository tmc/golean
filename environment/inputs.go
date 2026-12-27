package environment

import (
	"context"
	"crypto/sha256"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"github.com/tmc/golean/toolchain"
)

// buildDigest identifies project-local module artifacts and Lake configuration.
// Include split module data and indirect imports, even when the root module
// hasn't changed. Relative paths keep a relocated build's digest stable.
func buildDigest(ctx context.Context, root string) ([32]byte, error) {
	root, err := filepath.EvalSymlinks(root)
	if err != nil {
		return [32]byte{}, err
	}
	var files []string
	err = filepath.WalkDir(root, func(path string, d fs.DirEntry, err error) error {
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
		switch {
		case name == "lean-toolchain", name == "lakefile.toml", name == "lakefile.lean", name == "lake-manifest.json":
		case strings.HasSuffix(name, ".olean"), strings.HasSuffix(name, ".olean.private"), strings.HasSuffix(name, ".olean.server"), strings.HasSuffix(name, ".ir"):
		default:
			return nil
		}
		if !d.Type().IsRegular() {
			return fmt.Errorf("expected regular build input %s", path)
		}
		rel, err := filepath.Rel(root, path)
		if err != nil {
			return err
		}
		files = append(files, filepath.ToSlash(rel))
		return nil
	})
	if err != nil {
		return [32]byte{}, err
	}
	slices.Sort(files)
	h := sha256.New()
	sum := sha256.New()
	buf := make([]byte, 64<<10)
	for _, name := range files {
		if err := ctx.Err(); err != nil {
			return [32]byte{}, err
		}
		f, err := os.Open(filepath.Join(root, name))
		if err != nil {
			return [32]byte{}, err
		}
		sum.Reset()
		// Hide File.WriteTo so CopyBuffer reuses buf across files.
		_, err = io.CopyBuffer(sum, struct{ io.Reader }{f}, buf)
		f.Close()
		if err != nil {
			return [32]byte{}, err
		}
		fmt.Fprintf(h, "%q %x\n", name, sum.Sum(nil))
	}
	return [32]byte(h.Sum(nil)), ctx.Err()
}

// Provenance identifies the inputs to a declaration query. Root is the
// module imported by the query, which may differ from the defining module.
// BuildSHA256 covers project-local build artifacts and Lake configuration.
// External dependencies and native plugins must be tracked separately.
// QuerySHA256 identifies the Lean script. These are observations, not
// evidence of kernel replay or acceptance by a caller's axiom policy.
type Provenance struct {
	Toolchain   toolchain.Identity `json:"toolchain"`
	Root        string             `json:"root"`
	BuildSHA256 string             `json:"buildSHA256"`
	QuerySHA256 string             `json:"querySHA256"`
}

// finishQuery checks both ends of the query before attaching the digest.
// Callers must serialize rebuilds with inspection. A before-and-after
// comparison cannot detect a change that was reverted while Lean ran.
func finishQuery(ctx context.Context, tc toolchain.Toolchain, root, module string, before [32]byte, out any) error {
	after, err := buildDigest(ctx, root)
	if err != nil {
		return err
	}
	if before != after {
		return fmt.Errorf("project inputs changed during inspection")
	}
	p := Provenance{Toolchain: tc.Identity(), Root: module, BuildSHA256: fmt.Sprintf("%x", before), QuerySHA256: fmt.Sprintf("%x", QueryHash())}
	switch v := out.(type) {
	case *Declaration:
		v.Provenance = p
	case *[]Summary:
		for i := range *v {
			(*v)[i].Provenance = p
		}
	case *[]Inspection:
		for i := range *v {
			(*v)[i].Provenance = p
		}
	}
	return nil
}
