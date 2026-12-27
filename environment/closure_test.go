package environment

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/tmc/golean/internal/leanquery"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

func TestProjectionAxioms(t *testing.T) {
	dir, tc, names := projectionFixture(t)
	ctx := t.Context()
	rows, err := Summarize(ctx, dir, "Fix", append(names, "Box.cap", "clean")...)
	if err != nil {
		t.Fatal(err)
	}
	for _, r := range rows {
		if r.Provenance.Root != "Fix" || r.Provenance.Toolchain != tc.Identity() || len(r.Provenance.BuildSHA256) != 64 || r.Provenance.QuerySHA256 != fmt.Sprintf("%x", QueryHash()) {
			t.Fatalf("summary provenance: %+v", r.Provenance)
		}
		var want []string
		switch r.Name {
		case "clean":
		case "Box.cap":
			want = []string{"marker"}
		default:
			want = []string{"sorryAx"}
		}
		if !slices.Equal(r.Axioms, want) {
			t.Errorf("%s axioms = %v, want %v", r.Name, r.Axioms, want)
		}
	}

	d, err := Lookup(ctx, dir, "Fix", "use5")
	if err != nil {
		t.Fatal(err)
	}
	if d.Provenance != rows[0].Provenance {
		t.Fatal("lookup and summary inputs differ")
	}
	if !slices.Equal(d.Axioms, []string{"sorryAx"}) {
		t.Errorf("lookup use5: %v", d.Axioms)
	}

	// externalN occurs only in the type of the constructor, not in
	// the type of Box or the projection. It is not itself an axiom.
	check := strings.Replace(leanquery.Prelude, "import Lean", "import Lean\nimport Fix", 1) + `
open Lean in
run_meta do
  let deps ← GoLean.dependencies (Name.str (Name.mkSimple "Box") "cap")
  unless deps.contains (Name.mkSimple "externalN") do
    throwError "missing externalN"
`
	if err := os.WriteFile(filepath.Join(dir, "Reach.lean"), []byte(check), 0600); err != nil {
		t.Fatal(err)
	}
	if out, err := lake.Command(ctx, tc, dir, "env", "lean", "Reach.lean").CombinedOutput(); err != nil {
		t.Fatalf("reach: %v\n%s", err, out)
	}
}

// The order in which Lean exports declarations depends on their names.
// Exercise both entry points into the inductive/constructor cycle.
func projectionFixture(t *testing.T) (string, toolchain.Toolchain, []string) {
	t.Helper()
	pin := os.Getenv("GOLEAN_TEST_RELEASE")
	if pin == "" {
		t.Skip("set GOLEAN_TEST_RELEASE to a reviewed release")
	}
	dir := t.TempDir()
	var src strings.Builder
	src.WriteString("def Hole : Prop := sorry\n")
	var names []string
	for i := range 24 {
		fmt.Fprintf(&src, `structure G%[1]d : Prop where
  cap : True
  each : Hole
theorem use%[1]d (g : G%[1]d) : True := g.cap
`, i)
		names = append(names, fmt.Sprintf("use%d", i))
	}
	src.WriteString(`
axiom marker : Prop
opaque wrapped : Prop := marker
@[extern "golean_test_external"] opaque externalN : Nat
structure Box : Prop where
  cap : True
  other : wrapped
  eq : externalN = externalN
theorem clean : True := True.intro
`)
	for file, text := range map[string]string{
		"lean-toolchain": "leanprover/lean4:" + pin + "\n",
		"lakefile.toml":  "name = \"fixture\"\n[[lean_lib]]\nname = \"Fix\"\n",
		"Fix.lean":       src.String(),
	} {
		if err := os.WriteFile(filepath.Join(dir, file), []byte(text), 0600); err != nil {
			t.Fatal(err)
		}
	}
	ctx := t.Context()
	tc, err := toolchain.Subprocess(ctx, dir)
	if err != nil {
		t.Fatal(err)
	}
	if out, err := lake.Command(ctx, tc, dir, "build", "Fix").CombinedOutput(); err != nil {
		t.Fatalf("build: %v\n%s", err, out)
	}
	return dir, tc, names
}
