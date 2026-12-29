package environment

import (
	"context"
	"errors"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

func TestInspectEndToEnd(t *testing.T) {
	release := os.Getenv("GOLEAN_TEST_RELEASE")
	if release == "" {
		t.Skip("set GOLEAN_TEST_RELEASE")
	}
	dir := t.TempDir()
	proj := lake.Project{
		Name:      "inspectdemo",
		Release:   release,
		Libraries: []string{"Demo"},
		Files: map[string]string{
			"Demo.lean": `def helper (n : Nat) : Nat := n + 0

def «foo u».{u} (α : Type u) := α
def «foo v».{v} (α : Type v) := α
def quotedA.{u} (α : Type u) : «foo u» α → α := id
def quotedB.{v} (α : Type v) : «foo v» α → α := id
def quotedC.{«a b»} (α : Type «a b») : «foo u» α → α := id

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

	// Inspect of entire module (empty names).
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
	a, b, c := byName["quotedA"], byName["quotedB"], byName["quotedC"]
	if a.CanonicalTypeHash == "" || b.CanonicalTypeHash == "" || a.CanonicalTypeHash == b.CanonicalTypeHash || a.CanonicalTypeHash != c.CanonicalTypeHash || a.ExactTypeHash == c.ExactTypeHash {
		t.Fatal("quoted constants or universe parameters lost their identity")
	}
	clean := byName["clean_thm"]
	alpha := byName["alpha_thm"]
	weak := byName["weakened_thm"]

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
	wrong := tc
	wrong.Profile.Revision = "wrong"
	if bad, err := OpenSession(ctx, wrong, dir); err == nil {
		bad.Close()
		t.Fatal("session accepted wrong revision")
	}
	// Repeated queries share an import until the project changes.
	sess, err := OpenSession(ctx, tc, dir)
	if err != nil {
		t.Fatalf("OpenSession: %v", err)
	}
	defer sess.Close()
	cmd := sess.cmd
	if _, err := sess.Lookup(ctx, "Demo", "DefinitelyMissing"); !errors.Is(err, ErrQuery) {
		t.Fatalf("missing declaration: %v", err)
	}
	if err := sess.Ping(ctx); err != nil || sess.cmd != cmd {
		t.Fatalf("session did not recover from query error: %v", err)
	}

	t0 := time.Now()
	sRows, err := sess.Inspect(ctx, "Demo", "clean_thm", "foreign_thm")
	d1 := time.Since(t0)
	if err != nil {
		t.Fatalf("Session.Inspect 1: %v", err)
	}
	if len(sRows) != 2 || sRows[0].CanonicalTypeHash != clean.CanonicalTypeHash {
		t.Fatalf("unexpected Session.Inspect result: %+v", sRows)
	}

	if clean.Provenance.Root != "Demo" || clean.Provenance.Toolchain != tc.Identity() || clean.Provenance != sRows[0].Provenance {
		t.Fatalf("session provenance: %+v, want %+v", sRows[0].Provenance, clean.Provenance)
	}
	first := sess.cmd
	for range 2 {
		rows, err := sess.Summarize(ctx, "Demo", "clean_thm")
		if err != nil || len(rows) != 1 || rows[0].Name != "clean_thm" || rows[0].Provenance != clean.Provenance || sess.cmd != first {
			t.Fatalf("warm summary = %v, %v", rows, err)
		}
	}
	// A missing declaration must not break the session.
	if _, err := sess.Inspect(ctx, "Demo", "nonexistent_decl"); err == nil {
		t.Fatal("Session.Inspect accepted missing declaration")
	}

	// Rebuild Demo.lean with a new theorem and confirm the existing Session sees it.
	updated := proj.Files["Demo.lean"] + "\ntheorem added_thm : 2 + 2 = 4 := by rfl\n"
	if err := os.WriteFile(filepath.Join(dir, "Demo.lean"), []byte(updated), 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := lake.Build(ctx, tc, dir, lake.BuildOptions{WarningsAsErrors: true, QuietStderr: true}, "Demo"); err != nil {
		t.Fatalf("rebuild Demo: %v", err)
	}

	t1 := time.Now()
	addedRows, err := sess.Inspect(ctx, "Demo", "added_thm")
	d2 := time.Since(t1)
	if err != nil {
		t.Fatalf("Session.Inspect after rebuild: %v", err)
	}
	if sess.cmd == first {
		t.Fatal("reused worker after rebuild")
	}
	if len(addedRows) != 1 || addedRows[0].Kind != "theorem" {
		t.Fatalf("unexpected added_thm inspection: %+v", addedRows)
	}
	if addedRows[0].Provenance.BuildSHA256 == clean.Provenance.BuildSHA256 {
		t.Fatal("stale build digest after rebuild")
	}
	rebuilt := sess.cmd
	if _, err := sess.Summarize(ctx, "Init", "True.intro"); err != nil {
		t.Fatalf("switch module: %v", err)
	}
	if sess.cmd == rebuilt {
		t.Fatal("reused worker across modules")
	}
	t.Logf("Session.Inspect timings: call1=%v call2=%v (QueryHash=%x)", d1, d2, QueryHash())
}
