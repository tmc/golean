package toolchain

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestSelection(t *testing.T) {
	t.Setenv("ELAN_HOME", t.TempDir())
	for _, pin := range []string{"nightly", "../bad", "v4.37.x", "v4.38.0", "v4.37.1"} {
		if _, err := Open(t.Context(), pin); err == nil {
			t.Errorf("accepted %s", pin)
		}
	}
}
func TestCommand(t *testing.T) {
	root := t.TempDir()
	tc := Toolchain{Root: root}
	t.Setenv("LEAN_PATH", "stale")
	t.Setenv("LEAN_SYSROOT", "wrong")
	cmd := tc.Command(t.Context(), "lean")
	if cmd.Path != filepath.Join(root, "bin", "lean") {
		t.Fatal(cmd.Path)
	}
	for _, v := range cmd.Env {
		if strings.HasPrefix(v, "LEAN_") && v != "LEAN_SYSROOT="+root {
			t.Fatal(v)
		}
		if strings.HasPrefix(v, "PATH=") && !strings.HasPrefix(v, "PATH="+filepath.Join(root, "bin")+string(os.PathListSeparator)) {
			t.Fatal(v)
		}
	}
	if os.Getenv("LEAN_SYSROOT") != "wrong" {
		t.Fatal("changed parent environment")
	}
	if tc.Command(t.Context(), "../bad").Err == nil {
		t.Fatal("accepted relative executable")
	}
}
func ExampleOpen() {
	_, err := Open(context.Background(), "nightly")
	fmt.Println(err)
	// Output: invalid release "nightly"
}

func TestNearest(t *testing.T) {
	root := t.TempDir()
	inner := filepath.Join(root, "a b")
	child := filepath.Join(inner, "src")
	if err := os.MkdirAll(child, 0755); err != nil {
		t.Fatal(err)
	}
	for _, dir := range []string{root, inner} {
		if err := os.WriteFile(filepath.Join(dir, "lean-toolchain"), []byte("invalid"), 0600); err != nil {
			t.Fatal(err)
		}
		if got, err := Find(child); err != nil || got != dir {
			t.Fatalf("Find = %q, %v", got, err)
		}
	}
}

func ExampleFind() {
	dir, err := Find(".")
	fmt.Println(filepath.IsAbs(dir), err)
	// Output: true <nil>
}
