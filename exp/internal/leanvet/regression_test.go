package leanvet_test

import (
	"github.com/tmc/golean/exp/internal/leanvet"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
	"os"
	"path/filepath"
	"testing"
)

func TestTokens(t *testing.T) {
	dir := t.TempDir()
	writeFiles(t, dir, map[string]string{"A.lean": `def «sorry» := 1
axiom α : Prop
def quoteChar : Char := '"'
theorem unfinished : False := by sorry
def sorry' := 0
def αsorry := 2
def a := r#"a " sorry " b"#
theorem unfinished2 : False := by admit
`})
	link := filepath.Join(t.TempDir(), "root")
	if err := os.Symlink(dir, link); err != nil {
		t.Skip(err)
	}
	for _, root := range []string{dir, link} {
		r, err := leanvet.Run(t.Context(), leanvet.Options{Root: root, Fast: true})
		if err != nil {
			t.Fatal(err)
		}
		var lines []int
		for _, d := range r.Diagnostics {
			if d.Rule == "sorry-source" {
				lines = append(lines, d.Line)
			}
		}
		if len(lines) != 2 || lines[0] != 4 || lines[1] != 8 || !hasRule(r, "custom-axiom-source") {
			t.Errorf("%s: %+v", root, r.Diagnostics)
		}
	}
}

func TestWitnessReferences(t *testing.T) {
	dir := t.TempDir()
	writeFiles(t, dir, map[string]string{"A.lean": `theorem consumer (h : Checked) : 1 = 1 := rfl
theorem unused : Checked := trivial
#check unused
theorem used : Checked := trivial
theorem prop : Safe := proof used
theorem ordinary : 1 = 1 := by have h : True := trivial; rfl
`})
	r, err := leanvet.Run(t.Context(), leanvet.Options{Root: dir, Fast: true})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Diagnostics) != 1 || r.Diagnostics[0].Symbol != "unused" {
		t.Errorf("%+v", r.Diagnostics)
	}
}

func TestFullAudit(t *testing.T) {
	release := os.Getenv("GOLEAN_TEST_RELEASE")
	if release == "" {
		t.Skip("set GOLEAN_TEST_RELEASE")
	}
	dir := t.TempDir()
	writeFiles(t, dir, map[string]string{"lean-toolchain": "leanprover/lean4:" + release + "\n", "lakefile.toml": "name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\n", "Demo.lean": `@[extern "my_ext"] def extN : Nat := 0
theorem extLaw : extN = 0 := rfl
abbrev Triv : Prop := True
theorem aliasLaw (_x : Nat) : Triv := True.intro
theorem clean : 1 = 1 := rfl
axiom foreignProp : Prop
axiom foreignProof : foreignProp
theorem foreign_thm : foreignProp := foreignProof
def Hole : Prop := sorry
structure G5 : Prop where
  cap : True
  each : Hole
theorem use5 (g : G5) : True := g.cap
`})
	tc, err := toolchain.Subprocess(t.Context(), dir)
	if err != nil {
		t.Fatal(err)
	}
	if out, err := lake.Command(t.Context(), tc, dir, "build", "Demo").CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	r, err := leanvet.Run(t.Context(), leanvet.Options{Root: dir, Modules: []string{"Demo"}})
	if err != nil {
		t.Fatal(err)
	}
	want := map[string]string{"extLaw": "unsafe-extern", "aliasLaw": "vacuous-theorem", "use5": "axioms", "foreign_thm": "axioms"}
	for _, d := range r.Diagnostics {
		if d.Symbol == "clean" {
			t.Error(d)
		}
		if want[d.Symbol] == d.Rule {
			delete(want, d.Symbol)
		}
	}
	if len(want) > 0 {
		t.Errorf("missing %v: %+v", want, r.Diagnostics)
	}
}

func TestSourceContexts(t *testing.T) {
	for _, tt := range []struct{ src, rule string }{
		{"def n := \x60sorry", ""},
		{"def admit (p : Prop) := p\n#check admit\nexample : admit True := trivial", ""},
		{"def s := s!\"{{sorry}}\"", ""},
		{"def s := s!\"{(sorry : Nat)}\"", "sorry-source"},
		{"def s := r\"\\\"\nexample : True := sorry", "sorry-source"},
		{"def s := sorryAx _ true", "sorry-source"},
		{"@[simp] axiom a : True", "custom-axiom-source"},
		{"public axiom b : True", "custom-axiom-source"},
		{"axiom «c d» : True", "custom-axiom-source"},
		{"@[simp] theorem a : True := trivial", "vacuous-theorem"},
	} {
		dir := t.TempDir()
		writeFiles(t, dir, map[string]string{"A.lean": tt.src})
		r, err := leanvet.Run(t.Context(), leanvet.Options{Root: dir, Fast: true})
		if err != nil {
			t.Fatal(err)
		}
		if tt.rule == "" && len(r.Diagnostics) != 0 || tt.rule != "" && !hasRule(r, tt.rule) {
			t.Errorf("%q: %+v", tt.src, r.Diagnostics)
		}
	}
}
