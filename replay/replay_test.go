package replay

import (
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

func TestSourceHash(t *testing.T) {
	files, err := filepath.Glob("*.go")
	if err != nil {
		t.Fatal(err)
	}
	h := sha256.New()
	for _, name := range files {
		if strings.HasSuffix(name, "_test.go") {
			continue
		}
		b, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Fprintf(h, "%s\x00%x\n", name, sha256.Sum256(b))
	}
	if got, want := SourceHash(), fmt.Sprintf("%x", h.Sum(nil)); got != want {
		t.Fatalf("SourceHash() = %q, want %q", got, want)
	}
}

func TestNanodaNames(t *testing.T) {
	got := nanodaNames([]string{"propext", "GoGen.«github.com».tmc.«a-b».f._native.bv_decide.ax_1_1"})
	want := []string{"propext", "GoGen.github.com.tmc.a-b.f._native.bv_decide.ax_1_1"}
	if !slices.Equal(got, want) {
		t.Errorf("nanodaNames = %q, want %q", got, want)
	}
}

func TestCanceled(t *testing.T) {
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	p := Project{}
	r, err := p.Leanchecker(ctx, ".", "Root")
	if r.Status != Failed || !errors.Is(err, context.Canceled) {
		t.Errorf("canceled Leanchecker = %+v, %v", r, err)
	}
}

func project(t *testing.T) Project {
	dir, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	p := Project{Dir: dir, Env: []string{"MARKER=1"}}
	bin := filepath.Join(dir, "bin")
	if err := os.Mkdir(bin, 0o700); err != nil {
		t.Fatal(err)
	}
	t.Setenv("PATH", bin)
	script(t, dir, "lake", `
[ "$MARKER" = 1 ] || exit 4
if [ "$*" = "env lean --print-prefix" ]; then pwd; exit; fi
shift
exec "$@"
`)
	return p
}

func script(t *testing.T, dir, name, body string) {
	t.Helper()
	path := filepath.Join(dir, "bin", name)
	if err := os.WriteFile(path, []byte("#!/bin/sh\n"+body+"\n"), 0o700); err != nil {
		t.Fatal(err)
	}
}

func TestLeanchecker(t *testing.T) {
	for _, tt := range []struct {
		name   string
		root   string
		body   string
		want   Status
		detail string
	}{
		{"success", "Root", `[ "$*" = "A.Dep Root" ]`, Passed, ""},
		{"missing", "Root", "", Missing, "no leanchecker"},
		{"not executable", "Root", "exit 0", Incompatible, ""},
		{"missing root", "Absent", "exit 0", Failed, "was not built"},
		{"rejection", "Root", "echo rejected; exit 1", Failed, "rejected"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			p := project(t)
			if tt.body != "" {
				script(t, p.Dir, "leanchecker", tt.body)
			}
			if tt.want == Incompatible {
				if err := os.Chmod(filepath.Join(p.Dir, "bin", "leanchecker"), 0o600); err != nil {
					t.Fatal(err)
				}
			}
			for _, file := range []string{".lake/build/lib/lean/Root.olean", "dep/.lake/build/lib/lean/A/Dep.olean", "Ignore.olean"} {
				path := filepath.Join(p.Dir, file)
				if err := os.MkdirAll(filepath.Dir(path), 0o700); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(path, nil, 0o600); err != nil {
					t.Fatal(err)
				}
			}
			r, err := p.Leanchecker(t.Context(), p.Dir, tt.root)
			if r.Status != tt.want || (err == nil) != (tt.want == Passed) || !strings.Contains(r.Detail, tt.detail) {
				t.Fatalf("Leanchecker = %+v, %v", r, err)
			}
			if tt.want == Passed && (r.Modules != 2 || len(r.SHA256) != 64 || r.Path != filepath.Join(p.Dir, "bin", "leanchecker")) {
				t.Errorf("unexpected checker identity or modules: %+v", r)
			}
		})
	}
}

func TestNanoda(t *testing.T) {
	for _, tt := range []struct {
		name    string
		diag    string
		check   string
		targets []string
		want    Status
		calls   int
	}{
		{"ok", "", "exit 0", []string{"a"}, Passed, 3},
		{"partial", "", "exit 0", []string{"a", "b"}, Failed, 2},
		{"panic", "PANIC", "exit 0", []string{"a"}, Failed, 2},
		{"rejection", "", "echo rejected; exit 1", []string{"a"}, Failed, 3},
		{"missing", "", "", []string{"a"}, Missing, 1},
	} {
		t.Run(tt.name, func(t *testing.T) {
			p := project(t)
			script(t, p.Dir, "leanexport", `
echo '`+tt.diag+`' >&2
echo '{"in":1,"str":{"pre":0,"str":"a"}}
{"thm":{"name":1}}'
`)
			if tt.check != "" {
				script(t, p.Dir, "nanoda_bin", tt.check)
			}
			calls := 0
			ctx := t.Context()
			p.Command = func(c context.Context, dir string, env []string, name string, args ...string) *exec.Cmd {
				calls++
				if c != ctx || dir != p.Dir || !slices.Equal(env, p.Env) {
					t.Fatal("command lost caller context, directory or environment")
				}
				cmd := exec.CommandContext(c, name, args...)
				cmd.Dir, cmd.Env = dir, env
				return cmd
			}
			r, err := p.Nanoda(ctx, "Root", tt.targets, nil)
			if r.Status != tt.want || (err == nil) != (tt.want == Passed) || calls != tt.calls {
				t.Errorf("Nanoda = %+v, %v, %d calls; want %s, %d calls", r, err, calls, tt.want, tt.calls)
			}
			if r.Status == Passed && (len(r.SHA256) != 64 || len(r.ExporterSHA256) != 64) {
				t.Errorf("missing identity: %+v", r)
			}
			if files, err := filepath.Glob(filepath.Join(p.Dir, ".nanoda-*")); err != nil || len(files) != 0 {
				t.Errorf("temporary files %v, %v", files, err)
			}
		})
	}
}
