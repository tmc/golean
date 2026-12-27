package compiler

import (
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

// Run under each supported toolchain with GOLEAN_TEST_RELEASE=v4.x.y.
func TestDriverPolicy(t *testing.T) {
	pin := os.Getenv("GOLEAN_TEST_RELEASE")
	if pin == "" {
		t.Skip("set GOLEAN_TEST_RELEASE to a reviewed release")
	}
	dir := t.TempDir()
	for name, data := range map[string]string{
		"lean-toolchain": "leanprover/lean4:" + pin + "\n",
		"lakefile.toml":  "name = \"probe\"\n[[lean_lib]]\nname = \"Probe\"\n",
		"Probe.lean": `initialize IO.FS.writeFile "initializer-ran" "yes"

inductive Choice where
  | left | right

structure Pair where
  x : UInt32
  y : UInt32

@[export Sum] def sumPair (p : Pair) : UInt32 := p.x + p.y
def fastPair (p : Pair) : UInt32 := p.x + p.y
@[csimp] theorem sum_eq_fast : @sumPair = @fastPair := rfl
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	ctx := t.Context()
	// The driver runs in a subprocess. Exercise it on 4.34.0, which
	// has a reviewed subprocess revision but no native binding profile.
	check := toolchain.Project
	if pin == "v4.34.0" {
		check = toolchain.Subprocess
	}
	tc, err := check(ctx, dir)
	if err != nil {
		t.Fatal(err)
	}
	if out, err := lake.Command(ctx, tc, dir, "build", "Probe").CombinedOutput(); err != nil {
		t.Fatalf("build: %v\n%s", err, out)
	}
	marker := filepath.Join(dir, "initializer-ran")
	if err := os.Remove(marker); err != nil && !errors.Is(err, os.ErrNotExist) {
		t.Fatal(err)
	}
	r, err := Inspect(ctx, tc, dir, "Probe")
	if err != nil {
		t.Fatal(err)
	}
	if _, err := os.Stat(marker); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("initializer marker after inspection: %v", err)
	}
	d, err := r.Decode()
	if err != nil {
		t.Fatal(err)
	}
	if len(d.Exports) != 1 || d.Exports[0].Export != "Sum" || len(d.Types) != 1 || len(d.Types[0].Ctors) != 1 || len(d.Types[0].Ctors[0].Fields) != 2 {
		t.Fatalf("missing export or layout: %+v %+v", d.Exports, d.Types)
	}
	if pin == "v4.37.1" && (len(d.ConstructorIndices) != 1 || d.ConstructorIndices[0] != "Choice.ctorIdx") {
		t.Fatalf("constructor indices = %v", d.ConstructorIndices)
	}
	for _, e := range d.Policy {
		if e.Decl == "sum_eq_fast" && strings.Contains(e.Reason, "has csimp (sumPair -> fastPair)") {
			return
		}
	}
	t.Fatalf("missing csimp rule: %+v", d.Policy)
}

// A local csimp rule disappears from the imported extension. Its proof
// dependencies must still be visible to the translator.
func TestTranslationDriver(t *testing.T) {
	if os.Getenv("GOLEAN_TEST_RELEASE") != "v4.29.1" {
		t.Skip("set GOLEAN_TEST_RELEASE=v4.29.1")
	}
	dir := t.TempDir()
	for name, data := range map[string]string{
		"lean-toolchain": "leanprover/lean4:v4.29.1\n",
		"lakefile.toml":  "name = \"probe\"\n[[lean_lib]]\nname = \"Probe\"\n",
		"Probe.lean": `def slow (x : UInt32) := x + 1
@[noinline] def fast (x : UInt32) := 1 + x
axiom replacement : @slow = @fast
@[local csimp] theorem swap : @slow = @fast := replacement
@[export Apply] def applyRule (x : UInt32) := slow x
`,
		"driver.lean": TranslationDriver(),
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	ctx := t.Context()
	tc, err := toolchain.Subprocess(ctx, dir)
	if err != nil {
		t.Fatal(err)
	}
	if out, err := lake.Command(ctx, tc, dir, "build", "Probe").CombinedOutput(); err != nil {
		t.Fatalf("build: %v\n%s", err, out)
	}
	path, err := lake.Command(ctx, tc, dir, "env", "printenv", "LEAN_PATH").Output()
	if err != nil {
		t.Fatal(err)
	}
	cmd := tc.Command(ctx, "lean", "--run", "driver.lean", strings.TrimSpace(string(path)), "Probe")
	cmd.Dir = dir
	cmd.Stdin = strings.NewReader("probe\n")
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("driver: %v\n%s", err, out)
	}
	raw, err := description(string(out), "probe")
	if err != nil {
		t.Fatal(err)
	}
	d, err := (Record{Schema: 1, Root: "Probe", Raw: raw}).Decode()
	if err != nil {
		t.Fatal(err)
	}
	if len(d.Axioms) != 1 || d.Axioms[0].Decl != "applyRule" || !slices.Contains(d.Axioms[0].Axioms, "replacement") {
		t.Fatalf("missing replacement axiom: %+v", d.Axioms)
	}
}

// The compiler erases the reference to use5. The driver must still
// report the sorry reachable through the constructor of G5.
func TestDriverProjectionAxioms(t *testing.T) {
	pin := os.Getenv("GOLEAN_TEST_RELEASE")
	if pin == "" {
		t.Skip("set GOLEAN_TEST_RELEASE to a reviewed release")
	}
	dir := t.TempDir()
	for name, data := range map[string]string{
		"lean-toolchain": "leanprover/lean4:" + pin + "\n",
		"lakefile.toml":  "name = \"probe\"\n[[lean_lib]]\nname = \"Probe\"\n",
		"Probe.lean": `def Hole : Prop := sorry
structure G5 : Prop where
  cap : True
  each : Hole
theorem use5 (g : G5) : True := g.cap
@[export Hidden] def hidden (x : UInt32) : UInt32 :=
  let _ := use5
  x
@[export Clean] def cleanExport (x : UInt32) : UInt32 := x
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(data), 0600); err != nil {
			t.Fatal(err)
		}
	}
	ctx := t.Context()
	tc, err := toolchain.Subprocess(ctx, dir)
	if err != nil {
		t.Fatal(err)
	}
	if out, err := lake.Command(ctx, tc, dir, "build", "Probe").CombinedOutput(); err != nil {
		t.Fatalf("build: %v\n%s", err, out)
	}
	r, err := Inspect(ctx, tc, dir, "Probe")
	if err != nil {
		t.Fatal(err)
	}
	d, err := r.Decode()
	if err != nil {
		t.Fatal(err)
	}
	want := map[string][]string{"hidden": {"sorryAx"}, "cleanExport": nil}
	for _, row := range d.Axioms {
		a, ok := want[row.Decl]
		if !ok {
			t.Errorf("unexpected export %s", row.Decl)
			continue
		}
		if !slices.Equal(row.Axioms, a) {
			t.Errorf("%s axioms = %v, want %v", row.Decl, row.Axioms, a)
		}
		delete(want, row.Decl)
	}
	for name := range want {
		t.Errorf("missing export %s", name)
	}
}

func TestInspectionPanic(t *testing.T) {
	pin := os.Getenv("GOLEAN_TEST_RELEASE")
	if pin == "" {
		t.Skip("set GOLEAN_TEST_RELEASE")
	}
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "lean-toolchain"), []byte("leanprover/lean4:"+pin+"\n"), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "lakefile.toml"), []byte("name = \"panicprobe\"\n"), 0600); err != nil {
		t.Fatal(err)
	}
	tc, err := toolchain.Subprocess(t.Context(), dir)
	if err != nil {
		t.Fatal(err)
	}
	old := driver
	defer func() { driver = old }()
	driver = []byte(`def main (args : List String) : IO Unit := do
  let a : Array Nat := #[]
  IO.println s!"continued {a[args.length]!}"
`)
	t.Setenv("LEAN_ABORT_ON_PANIC", "0")
	_, err = Describe(t.Context(), tc, dir, "Demo")
	var exit *exec.ExitError
	if !errors.As(err, &exit) || !strings.Contains(err.Error(), "index out of bounds") || strings.Contains(err.Error(), "continued ") {
		t.Fatalf("inspection: %v", err)
	}
}
