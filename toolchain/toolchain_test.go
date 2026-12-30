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

func TestSubprocess(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("ELAN_HOME", dir)
	bin := filepath.Join(dir, "toolchains", "leanprover--lean4---v4.34.0", "bin")
	if err := os.MkdirAll(bin, 0755); err != nil {
		t.Fatal(err)
	}
	write := func(path, data string) {
		t.Helper()
		if err := os.WriteFile(path, []byte(data), 0755); err != nil {
			t.Fatal(err)
		}
	}
	write(filepath.Join(dir, "lean-toolchain"), "leanprover/lean4:v4.34.0\n")
	write(filepath.Join(bin, "lake"), "#!/bin/sh\necho 'Lake (Lean version 4.34.0)'\n")
	const revision = "293d5d0c0c3f3dded4688b3ccd6a33939ac5102b"
	for _, rev := range []string{revision, strings.Repeat("0", 40)} {
		write(filepath.Join(bin, "lean"), "#!/bin/sh\ncase $1 in\n--short-version) echo 4.34.0;;\n--githash) echo "+rev+";;\nesac\n")
		tc, err := Subprocess(t.Context(), dir)
		if rev == revision {
			if err != nil || !tc.ReviewedRevision() || tc.Profile.Revision != rev || tc.Profile.Headers != nil {
				t.Fatalf("Subprocess = %+v, %v", tc, err)
			}
		} else if err == nil || !strings.Contains(err.Error(), "expected revision") {
			t.Fatalf("wrong revision: %v", err)
		}
	}
	if _, err := Project(t.Context(), dir); err == nil || !strings.Contains(err.Error(), "unsupported Lean release") {
		t.Fatalf("Project accepted subprocess profile or failed for another reason: %v", err)
	}
}

func TestToolPath(t *testing.T) {
	tc := Toolchain{Root: t.TempDir()}
	bin := filepath.Join(tc.Root, "bin")
	if err := os.Mkdir(bin, 0755); err != nil {
		t.Fatal(err)
	}
	tool := filepath.Join(bin, "leanexport")
	if err := os.WriteFile(tool, []byte("#!/bin/sh\n"), 0755); err != nil {
		t.Fatal(err)
	}
	if path, err := tc.ToolPath("leanexport"); err != nil || path != tool {
		t.Fatalf("ToolPath = %q, %v, want %q", path, err, tool)
	}
	if err := os.WriteFile(filepath.Join(bin, "data"), nil, 0644); err != nil {
		t.Fatal(err)
	}
	t.Setenv("PATH", bin)
	for _, name := range []string{"", ".", "..", "data", "missing", "./leanexport", "../bin/leanexport", tool} {
		if path, err := tc.ToolPath(name); err == nil {
			t.Errorf("accepted %q as %q", name, path)
		}
	}
	if _, err := (Toolchain{Root: t.TempDir()}).ToolPath("leanexport"); err == nil {
		t.Error("found leanexport outside the selected installation")
	}
}
