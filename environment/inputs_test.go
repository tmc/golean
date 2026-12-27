package environment

import (
	"context"
	"errors"
	"os"
	"path/filepath"
	"testing"

	"github.com/tmc/golean/toolchain"
)

func TestBuildDigest(t *testing.T) {
	ctx := t.Context()
	digest := func(dir string) [32]byte {
		t.Helper()
		d, err := buildDigest(ctx, dir)
		if err != nil {
			t.Fatal(err)
		}
		return d
	}
	for _, name := range []string{"Demo.olean", "Demo.olean.private", "Demo.olean.server", "Demo.ir", "lakefile.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain"} {
		t.Run(name, func(t *testing.T) {
			a, b := t.TempDir(), t.TempDir()
			write := func(dir, name, data string) {
				t.Helper()
				if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
					t.Fatal(err)
				}
			}
			write(a, name, "old")
			write(b, name, "old")
			write(b, "log.txt", "extra")
			before := digest(a)
			if digest(b) != before {
				t.Fatal("relocation or unrelated file changed digest")
			}
			write(a, name, "new")
			if digest(a) == before {
				t.Fatal("build change did not affect digest")
			}
			var d Declaration
			if err := finishQuery(ctx, toolchain.Toolchain{}, a, "Demo", before, &d); err == nil || d.Provenance != (Provenance{}) {
				t.Fatal("accepted change during query")
			}
		})
	}
	canceled, cancel := context.WithCancel(ctx)
	cancel()
	if _, err := buildDigest(canceled, t.TempDir()); !errors.Is(err, context.Canceled) {
		t.Fatalf("canceled: %v", err)
	}
}
