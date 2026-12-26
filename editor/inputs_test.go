package editor

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestLakeInputs(t *testing.T) {
	for _, rel := range []string{
		".lake/build/lib/lean/Math/Foo.olean",
		".lake/build/lib/lean/Math/Foo.olean.private",
		".lake/build/lib/lean/Math/Foo.olean.server",
		".lake/build/lib/lean/Math/Foo.trace",
		".lake/packages/P/.lake/build/lib/lean/Foo.olean",
		"Foo.lean",
		"lake-manifest.json",
		"lean-toolchain",
	} {
		t.Run(rel, func(t *testing.T) {
			dir := t.TempDir()
			path := filepath.Join(dir, rel)
			if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
				t.Fatal(err)
			}
			snapshot := func() [32]byte {
				t.Helper()
				sum, err := inputs(dir)
				if err != nil {
					t.Fatal(err)
				}
				return sum
			}
			before := snapshot()
			// A rebuild can change just the payload, preserving header, size and mtime.
			header := strings.Repeat("x", 88)
			write := func(body string) {
				t.Helper()
				if err := os.WriteFile(path, []byte(header+body), 0600); err != nil {
					t.Fatal(err)
				}
			}
			write("a")
			st, err := os.Stat(path)
			if err != nil {
				t.Fatal(err)
			}
			after := snapshot()
			if before == after {
				t.Fatal("missed new input")
			}
			if err := os.WriteFile(filepath.Join(dir, "notes.txt"), nil, 0600); err != nil {
				t.Fatal(err)
			}
			if snapshot() != after {
				t.Fatal("unrelated file changed snapshot")
			}
			write("b")
			if err := os.Chtimes(path, st.ModTime(), st.ModTime()); err != nil {
				t.Fatal(err)
			}
			if snapshot() == after {
				t.Fatal("missed rebuilt input")
			}
			if err := os.Remove(path); err != nil {
				t.Fatal(err)
			}
			if snapshot() != before {
				t.Fatal("missed removed input")
			}
		})
	}
}
