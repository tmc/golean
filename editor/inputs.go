package editor

import (
	"crypto/sha256"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
)

// Conservative invalidation for small workspaces. External packages and
// plugin binaries must be watched by the caller.
func inputs(dir string) ([32]byte, error) {
	h := sha256.New()
	err := filepath.WalkDir(dir, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			if d.Name() == ".lake" || d.Name() == ".git" {
				return filepath.SkipDir
			}
			return nil
		}
		if filepath.Ext(path) != ".lean" && d.Name() != "lean-toolchain" && d.Name() != "lakefile.toml" && d.Name() != "lake-manifest.json" {
			return nil
		}
		b, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		fmt.Fprintf(h, "%q %x\n", path, sha256.Sum256(b))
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
