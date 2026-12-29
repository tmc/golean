package replay

import (
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// Set GOLEAN_REPLAY_RELEASE to request the live test. Lean versions that do
// not bundle nanoda need matching lean4export and nanoda_bin on PATH.
func TestReplayLive(t *testing.T) {
	release := os.Getenv("GOLEAN_REPLAY_RELEASE")
	if release == "" || testing.Short() {
		t.Skip("requires GOLEAN_REPLAY_RELEASE and live Lean tools")
	}
	dir := t.TempDir()
	for name, text := range map[string]string{
		"lean-toolchain": "leanprover/lean4:" + release + "\n",
		"lakefile.toml":  "name = \"probe\"\n[[lean_lib]]\nname = \"Probe\"\n",
		"Probe.lean":     "axiom allowed : True\ntheorem ok : True := True.intro\ntheorem needs : True := allowed\n",
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o600); err != nil {
			t.Fatal(err)
		}
	}
	ctx := t.Context()
	cmd := exec.CommandContext(ctx, "lake", "build", "Probe")
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("lake build: %v\n%s", err, out)
	}
	p := Project{Dir: dir}
	checked, err := p.Leanchecker(ctx, dir, "Probe")
	if err != nil || checked.Status != Passed || checked.Modules != 1 || checked.Inputs == nil {
		t.Fatalf("Leanchecker = %+v, %v", checked, err)
	}
	p.Revision = checked.Inputs.Revision
	for _, tt := range []struct {
		names, axioms []string
		want          Status
		detail        string
	}{
		{[]string{"ok"}, nil, Passed, ""},
		{[]string{"ok", "missing"}, nil, Failed, "missing"},
		{[]string{"needs"}, nil, Failed, "allowed"},
		{[]string{"needs"}, []string{"allowed"}, Passed, ""},
	} {
		r, err := p.Nanoda(ctx, "Probe", tt.names, tt.axioms)
		if r.Status == Passed {
			in := r.Inputs
			if in == nil || in.BuildSHA256 != checked.Inputs.BuildSHA256 || in.Revision != p.Revision ||
				!slices.Equal(in.Modules, []string{"Probe"}) || !slices.Equal(in.Theorems, tt.names) ||
				!slices.Equal(in.PermittedAxioms, tt.axioms) || len(in.ExportSHA256) != 64 {
				t.Fatalf("Nanoda inputs = %+v, Leanchecker inputs = %+v", in, checked.Inputs)
			}
		} else if r.Inputs != nil {
			t.Fatal("failed check returned verified inputs")
		}
		if r.Status != tt.want || (err == nil) != (tt.want == Passed) || !strings.Contains(r.Detail, tt.detail) {
			t.Errorf("Nanoda(%q,%q) = %+v, %v", tt.names, tt.axioms, r, err)
		}
	}
}
