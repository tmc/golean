package editor

import (
	"crypto/sha256"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
)

// Conservative invalidation for small workspaces. External packages and
// plugin binaries must be watched by the caller.
func inputs(dir string) ([32]byte, error) {
	h := sha256.New()
	sum := sha256.New()
	buf := make([]byte, 32<<10)
	err := filepath.WalkDir(dir, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			if d.Name() == ".git" {
				return filepath.SkipDir
			}
			return nil
		}
		// Lake rebuilds can change an imported module without touching
		// its source, trace or header. Hash the complete input, including
		// private and server data in split module builds.
		name := d.Name()
		switch {
		case name == "lean-toolchain", name == "lakefile.toml", name == "lake-manifest.json":
		case strings.HasSuffix(name, ".lean"), strings.HasSuffix(name, ".trace"):
		case strings.HasSuffix(name, ".olean"), strings.HasSuffix(name, ".olean.server"), strings.HasSuffix(name, ".olean.private"):
		default:
			return nil
		}
		if !d.Type().IsRegular() {
			return fmt.Errorf("expected regular editor input %s", path)
		}
		f, err := os.Open(path)
		if err != nil {
			return err
		}
		defer f.Close()
		// Hide File.WriteTo so CopyBuffer reuses the buffer across modules.
		sum.Reset()
		if _, err := io.CopyBuffer(sum, struct{ io.Reader }{f}, buf); err != nil {
			return err
		}
		fmt.Fprintf(h, "%q %x\n", path, sum.Sum(nil))
		return nil
	})
	return [32]byte(h.Sum(nil)), err
}

func (s *Session) fresh() error {
	got, err := inputs(s.cmd.Dir)
	if err != nil {
		return err
	}
	if got != s.snapshot {
		return fmt.Errorf("project inputs changed; rebuild dependencies and reopen %s", s.uri)
	}
	return nil
}
