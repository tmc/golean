package environment

import (
	"context"
	"os"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

func TestInspectEndToEnd(t *testing.T) {
	// Build a tiny self-contained Lake project using the local Lean 4.29.1
	// or 4.36.0 toolchain if installed.
	release := "v4.29.1"
	dir := t.TempDir()
	proj := lake.Project{
		Name:      "inspectdemo",
		Release:   release,
		Libraries: []string{"Demo"},
		Files: map[string]string{
			"Demo.lean": `def helper (n : Nat) : Nat := n + 0

axiom myForeignAxiom : Prop
axiom myForeignWitness : myForeignAxiom

theorem clean_thm (x : Nat) : helper x = x := by
  simp [helper]

theorem alpha_thm (y : Nat) : helper y = y := by
  simp [helper]

theorem weakened_thm (x : Nat) (_h : x = 0) : helper x = x := by
  simp [helper]

theorem foreign_thm : myForeignAxiom := myForeignWitness
`,
		},
	}
	if _, err := proj.Materialize(dir); err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(t.Context(), 2*time.Minute)
	defer cancel()

	tc, err := toolchain.Subprocess(ctx, dir)
	if err != nil {
		if os.IsNotExist(err) || strings.Contains(err.Error(), "no such file") {
			t.Skipf("Lean %s not installed: %v", release, err)
		}
		t.Fatalf("toolchain.Subprocess: %v", err)
	}
	if err := lake.Check(ctx, tc, dir); err != nil {
		t.Fatalf("lake.Check: %v", err)
	}
	buildRes, err := lake.Build(ctx, tc, dir, lake.BuildOptions{WarningsAsErrors: true, QuietStderr: true}, "Demo")
	if err != nil {
		t.Fatalf("lake.Build: %v (stdout=%s stderr=%s)", err, buildRes.Stdout, buildRes.Stderr)
	}

	// 1. One-shot Inspect of entire module (empty names).
	rows, err := InspectWithToolchain(ctx, tc, dir, "Demo")
	if err != nil {
		t.Fatalf("InspectWithToolchain: %v", err)
	}
	byName := make(map[string]Inspection, len(rows))
	for _, r := range rows {
		byName[r.Name] = r
	}
	for _, want := range []string{"helper", "clean_thm", "alpha_thm", "weakened_thm", "foreign_thm"} {
		if _, ok := byName[want]; !ok {
			t.Fatalf("missing inspected declaration %q", want)
		}
	}
	clean := byName["clean_thm"]
	alpha := byName["alpha_thm"]
	weak := byName["weakened_thm"]
	foreign := byName["foreign_thm"]

	if clean.CanonicalTypeHash == "" || clean.CanonicalTypeHash != alpha.CanonicalTypeHash {
		t.Fatalf("expected clean_thm and alpha_thm to share CanonicalTypeHash: %q vs %q", clean.CanonicalTypeHash, alpha.CanonicalTypeHash)
	}
	if clean.ExactTypeHash == alpha.ExactTypeHash {
		t.Fatalf("expected clean_thm and alpha_thm to differ in ExactTypeHash")
	}
	if clean.CanonicalTypeHash == weak.CanonicalTypeHash {
		t.Fatalf("weakened_thm matched clean_thm CanonicalTypeHash!")
	}
	if !slices.Contains(clean.TransitiveDeps, "helper") || !slices.Contains(clean.TypeTransitiveDeps, "helper") {
		t.Fatalf("clean_thm missing helper in transitive deps: all=%v type=%v", clean.TransitiveDeps, clean.TypeTransitiveDeps)
	}
	if err := CoreAxiomPolicy().Check(clean.Axioms); err != nil {
		t.Fatalf("clean_thm failed core axiom policy: %v (axioms=%v)", err, clean.Axioms)
	}
	if err := CoreAxiomPolicy().Check(foreign.Axioms); err == nil {
		t.Fatalf("foreign_thm passed core axiom policy! axioms=%v", foreign.Axioms)
	}
}
