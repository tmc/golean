package synthesis

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"strings"
	"testing"

	"github.com/tmc/golean/internal/leanquery"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

func ExampleMatchProposition() {
	q := Proposition{Module: "Demo", Theorem: "Demo.correct", Imports: []string{"Demo"}, Expected: "True"}
	_, err := MatchProposition(context.Background(), ".", q)
	fmt.Println(err)
	// Output: self or duplicate import "Demo"
}

func ExampleMatchPropositions() {
	qs := []Proposition{
		{Module: "Demo", Theorem: "correct", Expected: "True"},
		{Module: "Other", Theorem: "correct", Expected: "True"},
	}
	_, err := MatchPropositions(context.Background(), ".", qs)
	fmt.Println(err)
	// Output: proposition 1: different module or imports
}

func TestBatchInput(t *testing.T) {
	q := Proposition{Module: "Demo", Theorem: "foo", Expected: "True"}
	other := q
	other.Imports = []string{"Base"}
	for _, qs := range [][]Proposition{nil, {q, other}} {
		if got, err := MatchPropositions(t.Context(), ".", qs); got != nil || err == nil {
			t.Fatalf("invalid batch: %v, %v", got, err)
		}
	}
}

func TestPropositionInput(t *testing.T) {
	for _, q := range []Proposition{
		{},
		{Module: "Demo", Theorem: "demo", Expected: "\xff"},
		{Module: "Demo", Theorem: "demo", Expected: "True", Imports: []string{"Base", "Base"}},
	} {
		if _, err := MatchProposition(t.Context(), ".", q); err == nil {
			t.Errorf("accepted invalid input %+v", q)
		}
	}
}

func TestProjectModules(t *testing.T) {
	p := project{root: t.TempDir(), tc: toolchain.Toolchain{Root: t.TempDir()}}
	if err := os.MkdirAll(filepath.Join(p.tc.Root, "lib", "lean"), 0700); err != nil {
		t.Fatal(err)
	}
	paths := map[string]string{"Other": filepath.Join(t.TempDir(), "Other.olean")}
	if _, err := projectModules(p, paths); err == nil || !strings.Contains(err.Error(), "outside project snapshot") {
		t.Fatalf("external dependency: %v", err)
	}
}

func TestMatchProposition(t *testing.T) {
	release := os.Getenv("GOLEAN_TEST_RELEASE")
	if release == "" {
		t.Skip("set GOLEAN_TEST_RELEASE to an installed release")
	}
	ctx := t.Context()
	root := t.TempDir()
	files := map[string]string{
		"lean-toolchain": "leanprover/lean4:" + release + "\n",
		"lakefile.toml":  "name = \"demo\"\n[[lean_lib]]\nname = \"Base\"\n[[lean_lib]]\nname = \"Demo\"\n[[lean_lib]]\nname = \"Indirect\"\n",
		"Base.lean": `def Goal : Prop := True
theorem imported : True := trivial
def ViaMatch (x : Option Bool) : Prop :=
  match x with
  | some b => b = true
  | none => False
`,
		"Demo.lean": `import Base
initialize IO.FS.writeFile "candidate-ran" "yes"
theorem correct : Goal := trivial
theorem branch : ViaMatch (some true) := rfl
theorem unrelated : 1 = 1 := rfl
axiom bad : False
theorem depends : False := bad
theorem unfinished : False := by sorry
theorem poly {α : Type u} (x : α) : x = x := rfl
def privateGoal : Prop := True
`,
		"Indirect.lean": "import Demo\n",
	}
	for f, s := range files {
		if err := os.WriteFile(filepath.Join(root, f), []byte(s), 0600); err != nil {
			t.Fatal(err)
		}
	}
	tc, err := toolchain.Subprocess(ctx, root)
	if err != nil {
		t.Fatal(err)
	}
	if res, err := lake.Build(ctx, tc, root, lake.BuildOptions{}, "Indirect"); err != nil {
		t.Fatalf("%v: %+v", err, res)
	}
	marker := filepath.Join(root, "candidate-ran")
	if err := os.Remove(marker); err != nil && !os.IsNotExist(err) {
		t.Fatal(err)
	}
	for _, tt := range []struct {
		name, theorem, expected, imp string
		match, identical             bool
		failure                      string
	}{
		{"definition", "correct", "True", "", true, false, ""},
		{"same", "correct", "Goal", "Base", true, true, ""},
		{"inline match", "branch", "match (some true : Option Bool) with | some b => b = true | none => False", "Base", false, false, "fresh auxiliary"},
		{"imported match", "branch", "ViaMatch (some true)", "Base", true, true, ""},
		{"false", "correct", "False", "", false, false, ""},
		{"irrelevant", "unrelated", "True", "Base", false, false, ""},
		{"axiom dependency", "depends", "False", "", true, true, ""},
		{"unfinished", "unfinished", "False", "", true, true, ""},
		{"not theorem", "bad", "False", "", false, false, "not a theorem"},
		{"wrong module", "imported", "True", "Base", false, false, "not from Demo"},
		{"isolated", "correct", "privateGoal", "Base", false, false, "Lean synthesis"},
		{"indirect", "correct", "True", "Indirect", false, false, "expected imports include"},
		{"polymorphic", "poly", "True", "", false, false, "monomorphic"},
		{"placeholder", "correct", "_", "", false, false, "Lean synthesis"},
		{"non proposition", "correct", "Nat", "", false, false, "Lean synthesis"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			q := Proposition{Module: "Demo", Theorem: tt.theorem, Expected: tt.expected}
			if tt.imp != "" {
				q.Imports = []string{tt.imp}
			}
			got, err := MatchProposition(ctx, root, q)
			if tt.failure != "" {
				if err == nil || !strings.Contains(err.Error(), tt.failure) || !reflect.DeepEqual(got, Match{}) {
					t.Fatalf("got %+v, %v", got, err)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			if got.DefEq != tt.match || len(got.StatementID) != 64 || len(got.ExpectedID) != 64 || (got.StatementID == got.ExpectedID) != tt.identical {
				t.Fatalf("match %+v", got)
			}
			p := got.Provenance
			if got.Proposition.Theorem != q.Theorem || got.Proposition.Module != q.Module || got.Proposition.Expected != q.Expected {
				t.Fatalf("request %+v", got.Proposition)
			}
			if p.Toolchain != tc.Identity() || len(p.Script) != 64 || len(p.Sources) != 64 || len(p.Build) != 64 {
				t.Fatalf("provenance %+v", p)
			}
			if got.Modules["Demo"] != ".lake/build/lib/lean/Demo.olean" || got.Modules["Base"] != ".lake/build/lib/lean/Base.olean" {
				t.Fatalf("provenance %+v", got)
			}
			if tt.theorem == "unfinished" && strings.Join(got.Axioms, ",") != "sorryAx" {
				t.Fatalf("missing placeholder evidence: %v", got.Axioms)
			}
			if tt.theorem == "depends" && strings.Join(got.Axioms, ",") != "bad" {
				t.Fatalf("axioms %v", got.Axioms)
			}
		})
	}
	t.Run("batch", func(t *testing.T) {
		qs := []Proposition{
			{Module: "Demo", Theorem: "correct", Expected: "True"},
			{Module: "Demo", Theorem: "correct", Expected: "False", Imports: []string{"Init"}},
			{Module: "Demo", Theorem: "unfinished", Expected: "False"},
		}
		t.Setenv("GOLEAN_QUERY_CACHE", "off")
		rows, err := MatchPropositions(ctx, root, qs)
		if err != nil || len(rows) != 3 || !rows[0].DefEq || rows[1].DefEq || !rows[2].DefEq || strings.Join(rows[2].Axioms, ",") != "sorryAx" {
			t.Fatalf("batch: %+v, %v", rows, err)
		}
		if qs[0].Imports != nil || rows[0].StatementID != rows[1].StatementID || rows[0].ExpectedID == rows[1].ExpectedID {
			t.Fatal("mutated input or wrong row identity")
		}
		if runtime.GOOS == "darwin" || runtime.GOOS == "linux" {
			useCompiled(t, tc, []byte(leanquery.Prelude+encoder+matcher))
			compiled, err := MatchPropositions(ctx, root, qs)
			if err != nil || !reflect.DeepEqual(rows, compiled) {
				t.Fatalf("batch changed when compiled: %+v, %v", compiled, err)
			}
		}
		qs[1].Theorem = "missing"
		if got, err := MatchPropositions(ctx, root, qs); got != nil || err == nil || !strings.Contains(err.Error(), "unknown theorem") {
			t.Fatalf("partially valid batch returned %v, %v", got, err)
		}
	})
	if _, err := os.Stat(marker); !os.IsNotExist(err) {
		t.Fatalf("candidate initializer ran or stat failed: %v", err)
	}
}
