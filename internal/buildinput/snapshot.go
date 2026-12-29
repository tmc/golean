// Package buildinput identifies project-local Lean build artifacts.
package buildinput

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
)

// Snapshot returns the digest and sorted relative paths of project-local
// module artifacts and Lake configuration.
// Include split module data and indirect imports, even when the root module
// hasn't changed. Relative paths keep a relocated build's digest stable.
func Snapshot(ctx context.Context, root string) ([32]byte, []string, error) {
	root, err := filepath.EvalSymlinks(root)
	if err != nil {
		return [32]byte{}, nil, err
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
		return [32]byte{}, nil, err
	}
	slices.Sort(files)
	h := sha256.New()
	sum := sha256.New()
	buf := make([]byte, 64<<10)
	for _, name := range files {
		if err := ctx.Err(); err != nil {
			return [32]byte{}, nil, err
		}
		f, err := os.Open(filepath.Join(root, name))
		if err != nil {
			return [32]byte{}, nil, err
		}
		sum.Reset()
		// Hide File.WriteTo so CopyBuffer reuses buf across files.
		_, err = io.CopyBuffer(sum, struct{ io.Reader }{f}, buf)
		f.Close()
		if err != nil {
			return [32]byte{}, nil, err
		}
		fmt.Fprintf(h, "%q %x\n", name, sum.Sum(nil))
	}
	return [32]byte(h.Sum(nil)), files, ctx.Err()
}
