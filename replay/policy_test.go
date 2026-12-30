package replay

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestCheckAllowedRejectsSorryUnconditionally(t *testing.T) {
	p := Project{Dir: t.TempDir()}
	for _, ax := range [][]string{{"sorryAx"}, {"propext", "«sorryAx»"}} {
		r, err := p.CheckAllowed(t.Context(), p.Dir, "Root", []string{"ok"}, ax)
		if err == nil || r == nil || r.Status != Failed || !strings.Contains(err.Error(), "sorryAx") {
			t.Fatalf("CheckAllowed(%v) = (%+v, %v), want unconditional rejection", ax, r, err)
		}
	}
}

func TestCheckAllowedWithMocks(t *testing.T) {
	t.Run("leanchecker_and_nanoda_pass", func(t *testing.T) {
		p := project(t)
		script(t, p.Dir, "leanchecker", "exit 0")
		script(t, p.Dir, "leanexport", "echo '{\"in\":1,\"str\":{\"pre\":0,\"str\":\"ok\"}}'\necho '{\"thm\":{\"name\":1}}'")
		script(t, p.Dir, "nanoda_bin", "exit 0")

		r, err := p.CheckAllowed(t.Context(), p.Dir, "Root", []string{"ok"}, []string{"propext"})
		if err != nil || r == nil || r.Status != Passed || r.Checker != "nanoda" {
			t.Fatalf("CheckAllowed = (%+v, %v), want Passed via nanoda", r, err)
		}
	})

	t.Run("no_theorems_uses_leanchecker", func(t *testing.T) {
		p := project(t)
		script(t, p.Dir, "leanchecker", "exit 0")

		r, err := p.CheckAllowed(t.Context(), p.Dir, "Root", nil, []string{"propext"})
		if err != nil || r == nil || r.Status != Passed || r.Checker != "leanchecker" {
			t.Fatalf("CheckAllowed = (%+v, %v), want Passed via leanchecker", r, err)
		}
	})

	t.Run("nanoda_missing_fails_explicitly", func(t *testing.T) {
		p := project(t)
		script(t, p.Dir, "leanchecker", "exit 0")

		r, err := p.CheckAllowed(t.Context(), p.Dir, "Root", []string{"ok"}, []string{"propext"})
		if err == nil || r == nil || r.Status != Missing {
			t.Fatalf("CheckAllowed = (%+v, %v), want Status == Missing with error", r, err)
		}
	})

	t.Run("nanoda_policy_rejection", func(t *testing.T) {
		p := project(t)
		script(t, p.Dir, "leanchecker", "exit 0")
		script(t, p.Dir, "leanexport", "echo '{\"in\":1,\"str\":{\"pre\":0,\"str\":\"ok\"}}'\necho '{\"thm\":{\"name\":1}}'")
		script(t, p.Dir, "nanoda_bin", "echo disallowed axiom; exit 1")

		r, err := p.CheckAllowed(t.Context(), p.Dir, "Root", []string{"ok"}, []string{"propext"})
		if err == nil || r == nil || r.Status != Failed {
			t.Fatalf("CheckAllowed = (%+v, %v), want Failed", r, err)
		}
	})

	t.Run("leanchecker_rejection", func(t *testing.T) {
		p := project(t)
		script(t, p.Dir, "leanchecker", "echo bad; exit 1")
		r, err := p.CheckAllowed(t.Context(), p.Dir, "Root", []string{"ok"}, nil)
		if err == nil || r == nil || r.Status != Failed {
			t.Fatalf("CheckAllowed = (%+v, %v), want Failed", r, err)
		}
	})
}

func TestCheckAllowedLive(t *testing.T) {
	release := os.Getenv("GOLEAN_REPLAY_RELEASE")
	if release == "" || testing.Short() {
		t.Skip("requires GOLEAN_REPLAY_RELEASE and live Lean tools")
	}
	dir := t.TempDir()
	for name, text := range map[string]string{
		"lean-toolchain": "leanprover/lean4:" + release + "\n",
		"lakefile.toml":  "name = \"policyprobe\"\n[[lean_lib]]\nname = \"Probe\"\n",
		"Probe.lean":     "axiom customAx : True\ntheorem ok : True := True.intro\ntheorem usesCustom : True := customAx\ntheorem usesSorry : False := by sorry\n",
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	p := Project{Dir: dir}
	ctx := t.Context()
	if out, err := p.command(ctx, "lake", "build", "Probe").CombinedOutput(); err != nil {
		t.Fatalf("lake build: %v\n%s", err, out)
	}
	if r, err := p.CheckAllowed(ctx, dir, "Probe", nil, []string{"propext"}); err != nil || r.Status != Passed || r.Checker != "leanchecker" {
		t.Fatalf("CheckAllowed(no theorems) = (%+v, %v)", r, err)
	}
	r, err := p.CheckAllowed(ctx, dir, "Probe", []string{"ok"}, []string{"propext"})
	if r != nil && r.Status == Missing {
		if err == nil {
			t.Fatalf("CheckAllowed(ok) returned Missing without error: %+v", r)
		}
		t.Skipf("nanoda_bin/lean4export unavailable for %s (%v)", release, err)
	}
	if err != nil || r == nil || r.Status != Passed {
		t.Fatalf("CheckAllowed(ok) = (%+v, %v)", r, err)
	}
	if r, err := p.CheckAllowed(ctx, dir, "Probe", []string{"usesSorry"}, []string{"propext"}); err == nil || r.Status == Passed {
		t.Fatalf("CheckAllowed(usesSorry) unexpectedly passed: (%+v, %v)", r, err)
	}
	if r, err := p.CheckAllowed(ctx, dir, "Probe", []string{"usesCustom"}, []string{"propext"}); err == nil || r.Status == Passed {
		t.Fatalf("CheckAllowed(usesCustom without allow) unexpectedly passed: (%+v, %v)", r, err)
	}
	if r, err := p.CheckAllowed(ctx, dir, "Probe", []string{"usesCustom"}, []string{"propext", "customAx"}); err != nil || r.Status != Passed {
		t.Fatalf("CheckAllowed(usesCustom with allow) = (%+v, %v)", r, err)
	}
}
