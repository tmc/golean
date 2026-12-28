package editor

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"time"

	"github.com/tmc/golean/editor"
	"github.com/tmc/golean/toolchain"
)

func sandbox(t *testing.T) {
	t.Helper()
	switch runtime.GOOS {
	case "darwin":
	case "linux":
		if _, err := exec.LookPath("bwrap"); err != nil {
			t.Skip(err)
		}
	default:
		t.Skipf("unsupported platform %s", runtime.GOOS)
	}
}

func TestHomeReads(t *testing.T) {
	sandbox(t)
	home, ws, tc := t.TempDir(), t.TempDir(), t.TempDir()
	t.Setenv("HOME", home)
	for _, dir := range []string{ws, tc, home} {
		file := filepath.Join(dir, "marker")
		if err := os.WriteFile(file, []byte("marker"), 0600); err != nil {
			t.Fatal(err)
		}
		cmd := exec.Command("/bin/cat", file)
		cmd.Dir = ws
		if err := confine(cmd, tc); err != nil {
			t.Fatal(err)
		}
		out, err := cmd.Output()
		if dir == home {
			if err == nil || len(out) != 0 {
				t.Fatalf("unexpected home read: %q, %v", out, err)
			}
		} else if err != nil || string(out) != "marker" {
			t.Fatalf("read %s: %q, %v", file, out, err)
		}
	}
	cmd := exec.Command("/bin/true")
	cmd.Dir = home
	if err := confine(cmd, tc); err == nil {
		t.Fatal("allowed workspace covering home")
	}
}

func TestLakeServe(t *testing.T) {
	if testing.Short() {
		t.Skip("short: starts a Lake language server")
	}
	sandbox(t)
	ws := t.TempDir()
	// Use the repo's pinned lean-toolchain so toolchain.Subprocess succeeds.
	tcPin, err := os.ReadFile(filepath.Join("..", "..", "lean-toolchain"))
	if err != nil {
		t.Skipf("read lean-toolchain: %v", err)
	}
	if err := os.WriteFile(filepath.Join(ws, "lean-toolchain"), tcPin, 0o600); err != nil {
		t.Fatal(err)
	}
	lakefile := "name = \"probe\"\n[[lean_lib]]\nname = \"Probe\"\n"
	if err := os.WriteFile(filepath.Join(ws, "lakefile.toml"), []byte(lakefile), 0o600); err != nil {
		t.Fatal(err)
	}
	srcFile := filepath.Join(ws, "Probe.lean")
	if err := os.WriteFile(srcFile, []byte("theorem ok : 1 = 1 := rfl\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	ctx, cancel := context.WithTimeout(t.Context(), 60*time.Second)
	defer cancel()
	if _, err := toolchain.Subprocess(ctx, ws); err != nil {
		t.Skipf("toolchain unavailable: %v", err)
	}
	dir := filepath.Join(ws, ".lake", "build", "lib", "lean")
	if err := os.MkdirAll(dir, 0700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "Other.olean"), []byte("initial"), 0600); err != nil {
		t.Fatal(err)
	}
	s, err := Open(ctx, srcFile)
	if err != nil {
		t.Fatal(err)
	}
	defer s.Close()

	r1, err := s.Check(ctx, 1, "theorem ok : 1 = 1 := by\n  rfl\n", &editor.Position{Line: 1, Character: 2})
	if err != nil {
		t.Fatalf("Check v1: %v (stderr: %s)", err, s.Stderr())
	}
	if len(r1.Diagnostics) != 0 {
		t.Fatalf("Check v1 unexpected diagnostics: %+v", r1.Diagnostics)
	}
	var goalCheck struct{ Goals []string }
	if err := json.Unmarshal(r1.Goals, &goalCheck); err != nil || len(goalCheck.Goals) == 0 {
		t.Fatalf("invalid goals JSON %q: %v", r1.Goals, err)
	}

	r2, err := s.Check(ctx, 2, "theorem bad : 1 = 2 := by\n  rfl\n", nil)
	if err != nil {
		t.Fatalf("Check v2: %v", err)
	}
	if len(r2.Diagnostics) == 0 {
		t.Fatalf("Check v2 expected diagnostic for 1 = 2, got none")
	}
	if err := os.WriteFile(filepath.Join(dir, "Other.olean"), []byte("rebuilt"), 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := s.Check(ctx, 3, "example : True := trivial", nil); err == nil || !strings.Contains(err.Error(), "project inputs changed") {
		t.Fatalf("stale result after rebuild: %v", err)
	}
}

func ExampleOpen() {
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	_, err := Open(ctx, "Example.lean")
	fmt.Println(err != nil)
	// Output: true
}

func ExampleOpenLake() {
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	_, err := OpenLake(ctx, "Example.lean")
	fmt.Println(err != nil)
	// Output: true
}
