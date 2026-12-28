//go:build darwin || linux

package batchinspect

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"slices"
	"sync"
	"syscall"
	"testing"
	"time"

	"github.com/tmc/golean/environment"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

const testLeanRelease = "v4.37.1"

func testRelease() string {
	if r := os.Getenv("GOLEAN_TEST_RELEASE"); r != "" {
		return r
	}
	return testLeanRelease
}

// syntheticFixture describes a built multi-module synthetic Lean 4 project
// containing a local path dependency (Dep) and three root library modules
// (Bench.Core, Bench.Props, Bench.Api) with 28 declarations, transitive
// dependencies, and standard axioms.
type syntheticFixture struct {
	dir        string
	tc         toolchain.Toolchain
	modules    []string
	coreDecls  []string
	propsDecls []string
	apiDecls   []string
}

var (
	templateOnce sync.Once
	templateDir  string
	templateTC   toolchain.Toolchain
	templateErr  error
)

func syntheticCoreNames() []string {
	return []string{
		"Bench.Core.bump",
		"Bench.Core.bump_pos",
		"Bench.Core.choice_ex",
		"Bench.Core.double",
		"Bench.Core.double_add",
		"Bench.Core.double_zero",
		"Bench.Core.quad",
		"Bench.Core.triple",
	}
}

func syntheticPropsNames() []string {
	return []string{
		"Bench.Props.bump_ne_zero",
		"Bench.Props.double_eq_scale",
		"Bench.Props.fn_ext_double",
		"Bench.Props.nonempty_nat",
		"Bench.Props.prop_equiv",
		"Bench.Props.quad_eq_double",
		"Bench.Props.quot_lift_id",
		"Bench.Props.triple_zero",
	}
}

func syntheticAPINames() []string {
	return []string{
		"Bench.Api.api_bump_pos",
		"Bench.Api.api_choice_witness",
		"Bench.Api.api_double_add",
		"Bench.Api.api_double_scale",
		"Bench.Api.api_fn_ext",
		"Bench.Api.api_prop_equiv",
		"Bench.Api.api_quad_zero",
		"Bench.Api.api_quot_id",
	}
}

func materializeAndBuildSynthetic(ctx context.Context, root, release string) (toolchain.Toolchain, error) {
	depDir := filepath.Join(root, "deps", "dep")
	depProj := lake.Project{
		Name:      "dep",
		Release:   release,
		Libraries: []string{"Dep"},
		Files: map[string]string{
			"Dep.lean": `namespace Dep

def scale (k n : Nat) : Nat := k * n

def offset (n : Nat) : Nat := n + 1

theorem scale_zero (n : Nat) : scale 0 n = 0 := Nat.zero_mul n

theorem scale_one (n : Nat) : scale 1 n = n := Nat.one_mul n

end Dep
`,
		},
	}
	if _, err := depProj.Materialize(depDir); err != nil {
		return toolchain.Toolchain{}, fmt.Errorf("materialize dep: %w", err)
	}

	rootProj := lake.Project{
		Name:      "bench",
		Release:   release,
		Libraries: []string{"Bench"},
		Requires: []lake.Dependency{
			{Name: "dep", Path: "deps/dep"},
		},
		Files: map[string]string{
			"Bench.lean": `import Bench.Core
import Bench.Props
import Bench.Api
`,
			"Bench/Core.lean": `import Dep

namespace Bench.Core

def double (n : Nat) : Nat := Dep.scale 2 n

def triple (n : Nat) : Nat := Dep.scale 3 n

def quad (n : Nat) : Nat := double (double n)

def bump (n : Nat) : Nat := Dep.offset n

theorem double_zero : double 0 = 0 := rfl

theorem double_add (a b : Nat) : double (a + b) = double a + double b :=
  Nat.mul_add 2 a b

theorem bump_pos (n : Nat) : 0 < bump n :=
  Nat.succ_pos n

theorem choice_ex (P : Nat → Prop) (h : ∃ n, P n) : P (Classical.choose h) :=
  Classical.choose_spec h

end Bench.Core
`,
			"Bench/Props.lean": `import Bench.Core

namespace Bench.Props

theorem double_eq_scale (n : Nat) : Bench.Core.double n = Dep.scale 2 n := rfl

theorem quad_eq_double (n : Nat) : Bench.Core.quad n = Bench.Core.double (Bench.Core.double n) := rfl

theorem triple_zero : Bench.Core.triple 0 = 0 := rfl

theorem bump_ne_zero (n : Nat) : Bench.Core.bump n ≠ 0 :=
  Nat.succ_ne_zero n

theorem prop_equiv (p q : Prop) (h : p ↔ q) : p = q :=
  propext h

theorem fn_ext_double : (fun n => Bench.Core.double n) = (fun n => Dep.scale 2 n) :=
  funext double_eq_scale

theorem quot_lift_id (n : Nat) :
    Quot.lift (fun x : Nat => x) (fun _ _ (h : _ = _) => h) (Quot.mk (@Eq Nat) n) = n := rfl

theorem nonempty_nat : Nonempty Nat := ⟨0⟩

end Bench.Props
`,
			"Bench/Api.lean": `import Bench.Props

namespace Bench.Api

theorem api_double_scale (n : Nat) : Bench.Core.double n = Dep.scale 2 n :=
  Bench.Props.double_eq_scale n

theorem api_double_add (a b : Nat) :
    Bench.Core.double (a + b) = Bench.Core.double a + Bench.Core.double b :=
  Bench.Core.double_add a b

theorem api_quad_zero : Bench.Core.quad 0 = 0 := by
  rw [Bench.Props.quad_eq_double, Bench.Core.double_zero, Bench.Core.double_zero]

theorem api_bump_pos (n : Nat) : 0 < Bench.Core.bump n :=
  Bench.Core.bump_pos n

theorem api_prop_equiv (p q : Prop) (h : p ↔ q) : p = q :=
  Bench.Props.prop_equiv p q h

theorem api_fn_ext :
    (fun n => Bench.Core.double n) = (fun n => Dep.scale 2 n) :=
  Bench.Props.fn_ext_double

theorem api_quot_id (n : Nat) :
    Quot.lift (fun x : Nat => x) (fun _ _ (h : _ = _) => h) (Quot.mk (@Eq Nat) n) = n :=
  Bench.Props.quot_lift_id n

theorem api_choice_witness (P : Nat → Prop) (h : ∃ n, P n) :
    P (Classical.choose h) :=
  Bench.Core.choice_ex P h

end Bench.Api
`,
		},
	}
	if _, err := rootProj.Materialize(root); err != nil {
		return toolchain.Toolchain{}, fmt.Errorf("materialize root: %w", err)
	}

	tc, err := toolchain.Subprocess(ctx, root)
	if err != nil {
		return toolchain.Toolchain{}, fmt.Errorf("toolchain: %w", err)
	}
	if bres, err := lake.Build(ctx, tc, root, lake.BuildOptions{}, "Bench"); err != nil {
		var stdout string
		if bres != nil {
			stdout = bres.Stdout
		}
		return toolchain.Toolchain{}, fmt.Errorf("lake build Bench: %w\nstdout:\n%s", err, stdout)
	}
	// Seed a package artifact under .lake/packages and a .ir artifact under
	// .lake/build so mutation tests can exercise .lake/packages and .ir files
	// deterministically. Use a name outside the import graph because Lean
	// 4.29 reads matching .ir files even for classic modules.
	pkgArtDir := filepath.Join(root, ".lake", "packages", "extra", ".lake", "build", "lib", "lean")
	if err := os.MkdirAll(pkgArtDir, 0755); err != nil {
		return toolchain.Toolchain{}, err
	}
	if err := os.WriteFile(filepath.Join(pkgArtDir, "Extra.olean"), []byte("synthetic-pkg-olean-v1"), 0600); err != nil {
		return toolchain.Toolchain{}, err
	}
	irPath := filepath.Join(root, ".lake", "build", "lib", "lean", "Bench", "MutationOnly.ir")
	if err := os.WriteFile(irPath, []byte("synthetic-lean-ir-payload-0123456789abcdef0123456789abcdef"), 0600); err != nil {
		return toolchain.Toolchain{}, err
	}
	return tc, nil
}

// buildSyntheticTemplate builds the synthetic Lean project once per test binary
// into an OS temp directory cleaned up at process exit (via TestMain).
func buildSyntheticTemplate(tb testing.TB) (string, toolchain.Toolchain) {
	tb.Helper()
	if os.Getenv("GOLEAN_TEST_RELEASE") == "" && os.Getenv("GOLEAN_BENCH_BATCH") != "1" {
		tb.Skip("set GOLEAN_TEST_RELEASE")
	}
	templateOnce.Do(func() {
		dir, err := os.MkdirTemp("", "golean-batchinspect-tpl-")
		if err != nil {
			templateErr = err
			return
		}
		ctx, cancel := context.WithTimeout(context.Background(), 3*time.Minute)
		defer cancel()
		tc, err := materializeAndBuildSynthetic(ctx, dir, testRelease())
		if err != nil {
			_ = os.RemoveAll(dir)
			templateErr = err
			return
		}
		templateDir = dir
		templateTC = tc
	})
	if templateErr != nil {
		tb.Fatalf("build synthetic Lean %s fixture: %v", testRelease(), templateErr)
	}
	return templateDir, templateTC
}

// cloneDir copies src into dst using APFS copy-on-write clones when available,
// falling back to a recursive copy on Linux.
func cloneDir(src, dst string) error {
	if err := os.MkdirAll(filepath.Dir(dst), 0755); err != nil {
		return err
	}
	if out, err := exec.Command("cp", "-Rc", src, dst).CombinedOutput(); err == nil {
		return nil
	} else {
		// Fall back to standard recursive copy if -c is unsupported (e.g. non-APFS).
		if out2, err2 := exec.Command("cp", "-R", src, dst).CombinedOutput(); err2 != nil {
			return fmt.Errorf("cp -Rc (%v: %s) and cp -R (%v: %s) failed", err, out, err2, out2)
		}
	}
	return nil
}

// cloneSyntheticProject returns an isolated copy of the built synthetic project
// inside t.TempDir().
func cloneSyntheticProject(tb testing.TB) syntheticFixture {
	tb.Helper()
	tplDir, tc := buildSyntheticTemplate(tb)
	dst := filepath.Join(tb.TempDir(), "proj")
	if err := cloneDir(tplDir, dst); err != nil {
		tb.Fatalf("clone synthetic fixture: %v", err)
	}
	return syntheticFixture{
		dir:        dst,
		tc:         tc,
		modules:    []string{"Bench.Core", "Bench.Props", "Bench.Api"},
		coreDecls:  syntheticCoreNames(),
		propsDecls: syntheticPropsNames(),
		apiDecls:   syntheticAPINames(),
	}
}

func TestMain(m *testing.M) {
	code := m.Run()
	if templateDir != "" {
		_ = os.RemoveAll(templateDir)
	}
	os.Exit(code)
}

func assertEqualWithJSON(t *testing.T, label string, got, want any) {
	t.Helper()
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("%s: reflect.DeepEqual mismatch:\n got: %#v\nwant: %#v", label, got, want)
	}
	gotJSON, err := json.Marshal(got)
	if err != nil {
		t.Fatalf("%s: marshal got: %v", label, err)
	}
	wantJSON, err := json.Marshal(want)
	if err != nil {
		t.Fatalf("%s: marshal want: %v", label, err)
	}
	if string(gotJSON) != string(wantJSON) {
		t.Fatalf("%s: JSON mismatch:\n got: %s\nwant: %s", label, gotJSON, wantJSON)
	}
}

func waitProcessGone(t *testing.T, pid int) {
	t.Helper()
	if pid <= 0 {
		return
	}
	deadline := time.Now().Add(3 * time.Second)
	for time.Now().Before(deadline) {
		err := syscall.Kill(pid, 0)
		if errors.Is(err, syscall.ESRCH) {
			return
		}
		time.Sleep(10 * time.Millisecond)
	}
	t.Fatalf("worker pid %d still alive after termination", pid)
}

func TestQueryHashParity(t *testing.T) {
	if got, want := QueryHash(), environment.QueryHash(); got != want {
		t.Fatalf("QueryHash() = %x, want %x", got, want)
	}
}

func TestCleanReplayEquality(t *testing.T) {
	ctx := t.Context()
	fix := cloneSyntheticProject(t)

	// Collect clean reference results via environment one-shot APIs and
	// environment.OpenSession.
	refList := make(map[string][]string, len(fix.modules))
	refLookup := make(map[string]*environment.Declaration)
	refSummary := make(map[string][]environment.Summary)
	refInspect := make(map[string][]environment.Inspection)

	modDecls := map[string][]string{
		"Bench.Core":  fix.coreDecls,
		"Bench.Props": fix.propsDecls,
		"Bench.Api":   fix.apiDecls,
	}

	envSess, err := environment.OpenSession(ctx, fix.tc, fix.dir)
	if err != nil {
		t.Fatalf("environment.OpenSession: %v", err)
	}
	defer envSess.Close()

	for _, mod := range fix.modules {
		names, err := envSess.List(ctx, mod)
		if err != nil {
			t.Fatalf("envSess.List(%s): %v", mod, err)
		}
		refList[mod] = names
		for _, wantName := range modDecls[mod] {
			if !slices.Contains(names, wantName) {
				t.Fatalf("module %s list %v missing %q", mod, names, wantName)
			}
		}

		firstDecl := modDecls[mod][0]
		decl, err := envSess.Lookup(ctx, mod, firstDecl)
		if err != nil {
			t.Fatalf("envSess.Lookup(%s, %s): %v", mod, firstDecl, err)
		}
		refLookup[mod] = decl

		sums, err := envSess.Summarize(ctx, mod, modDecls[mod]...)
		if err != nil {
			t.Fatalf("envSess.Summarize(%s): %v", mod, err)
		}
		refSummary[mod] = sums

		insps, err := envSess.Inspect(ctx, mod, modDecls[mod]...)
		if err != nil {
			t.Fatalf("envSess.Inspect(%s): %v", mod, err)
		}
		refInspect[mod] = insps
	}

	// Cross-check one-shot environment APIs on Bench.Api as well.
	oneshotDecl, err := environment.Lookup(ctx, fix.dir, "Bench.Api", fix.apiDecls[0])
	if err != nil {
		t.Fatalf("environment.Lookup: %v", err)
	}
	assertEqualWithJSON(t, "one-shot vs OpenSession Lookup", oneshotDecl, refLookup["Bench.Api"])
	oneshotInsp, err := environment.Inspect(ctx, fix.dir, "Bench.Api", fix.apiDecls...)
	if err != nil {
		t.Fatalf("environment.Inspect: %v", err)
	}
	assertEqualWithJSON(t, "one-shot vs OpenSession Inspect", oneshotInsp, refInspect["Bench.Api"])

	// Interleave requests across all 3 modules so RunBatch exercises module
	// grouping while returning results in original request order.
	reqs := []Request{
		{Kind: KindList, Module: "Bench.Api"},
		{Kind: KindLookup, Module: "Bench.Core", Name: fix.coreDecls[0]},
		{Kind: KindSummary, Module: "Bench.Props", Names: fix.propsDecls},
		{Kind: KindInspect, Module: "Bench.Api", Names: fix.apiDecls},
		{Kind: KindList, Module: "Bench.Core"},
		{Kind: KindLookup, Module: "Bench.Props", Name: fix.propsDecls[0]},
		{Kind: KindSummary, Module: "Bench.Api", Names: fix.apiDecls},
		{Kind: KindInspect, Module: "Bench.Core", Names: fix.coreDecls},
		{Kind: KindList, Module: "Bench.Props"},
		{Kind: KindLookup, Module: "Bench.Api", Name: fix.apiDecls[0]},
		{Kind: KindSummary, Module: "Bench.Core", Names: fix.coreDecls},
		{Kind: KindInspect, Module: "Bench.Props", Names: fix.propsDecls},
	}

	s, err := Open(ctx, fix.dir, Options{Mode: ModeImmutable, Toolchain: &fix.tc})
	if err != nil {
		t.Fatalf("Open(ModeImmutable): %v", err)
	}
	defer s.Close()

	if got := s.Stats().DigestPasses; got != 0 {
		t.Fatalf("Open(ModeImmutable) DigestPasses = %d, want 0", got)
	}

	results, err := s.RunBatch(ctx, reqs)
	if err != nil {
		t.Fatalf("RunBatch: %v", err)
	}
	if len(results) != len(reqs) {
		t.Fatalf("RunBatch len = %d, want %d", len(results), len(reqs))
	}

	stats := s.Stats()
	if stats.DigestPasses != 2 {
		t.Fatalf("RunBatch DigestPasses = %d, want 2", stats.DigestPasses)
	}
	if stats.BatchCount != 1 {
		t.Fatalf("RunBatch BatchCount = %d, want 1", stats.BatchCount)
	}
	if stats.RequestCount != len(reqs) {
		t.Fatalf("RunBatch RequestCount = %d, want %d", stats.RequestCount, len(reqs))
	}
	if stats.WorkerSpawns != 3 {
		t.Fatalf("RunBatch WorkerSpawns = %d, want 3 (1 per module)", stats.WorkerSpawns)
	}

	for i, res := range results {
		req := reqs[i]
		if res.Kind != req.Kind || res.Module != req.Module {
			t.Fatalf("result[%d] header = (%v, %s), want (%v, %s)", i, res.Kind, res.Module, req.Kind, req.Module)
		}
		switch req.Kind {
		case KindList:
			assertEqualWithJSON(t, fmt.Sprintf("RunBatch[%d] List %s", i, req.Module), res.Names, refList[req.Module])
		case KindLookup:
			assertEqualWithJSON(t, fmt.Sprintf("RunBatch[%d] Lookup %s", i, req.Module), res.Declaration, refLookup[req.Module])
		case KindSummary:
			assertEqualWithJSON(t, fmt.Sprintf("RunBatch[%d] Summary %s", i, req.Module), res.Summaries, refSummary[req.Module])
		case KindInspect:
			assertEqualWithJSON(t, fmt.Sprintf("RunBatch[%d] Inspect %s", i, req.Module), res.Inspections, refInspect[req.Module])
		}
	}

	// Spot-check key populated provenance and inspection fields directly.
	apiInsp := results[3].Inspections
	if len(apiInsp) != len(fix.apiDecls) {
		t.Fatalf("Bench.Api inspections len = %d, want %d", len(apiInsp), len(fix.apiDecls))
	}
	for _, row := range apiInsp {
		if row.Provenance.BuildSHA256 == "" || row.Provenance.QuerySHA256 == "" {
			t.Fatalf("missing provenance hashes on %s: %+v", row.Name, row.Provenance)
		}
		if row.Provenance.Root != "Bench.Api" || row.Provenance.Toolchain.Release == "" {
			t.Fatalf("unexpected provenance metadata on %s: %+v", row.Name, row.Provenance)
		}
		if row.CanonicalTypeHash == "" || row.ExactTypeHash == "" {
			t.Fatalf("missing type hashes on %s: %+v", row.Name, row)
		}
		if len(row.TransitiveDeps) == 0 {
			t.Fatalf("expected non-empty TransitiveDeps on %s", row.Name)
		}
	}
	// Verify axioms on Bench.Api.api_choice_witness and api_prop_equiv.
	var foundChoice, foundProp bool
	for _, row := range apiInsp {
		if row.Name == "Bench.Api.api_choice_witness" {
			foundChoice = true
			if !slices.Contains(row.Axioms, "Classical.choice") {
				t.Fatalf("api_choice_witness axioms = %v, want Classical.choice", row.Axioms)
			}
		}
		if row.Name == "Bench.Api.api_prop_equiv" {
			foundProp = true
			if !slices.Contains(row.Axioms, "propext") {
				t.Fatalf("api_prop_equiv axioms = %v, want propext", row.Axioms)
			}
		}
	}
	if !foundChoice || !foundProp {
		t.Fatalf("missing expected declarations in Bench.Api inspections")
	}

	// Now verify adaptive Do/Tx replay equality across all 3 modules in 1 batch.
	var (
		listRefs    = make(map[string]ListRef)
		lookupRefs  = make(map[string]DeclRef)
		summaryRefs = make(map[string]SummaryRef)
		inspectRefs = make(map[string]InspectRef)
		staleTx     *Tx
	)
	beforeDoDigests := s.Stats().DigestPasses
	batchRes, err := s.Do(ctx, func(tx *Tx) error {
		staleTx = tx
		for _, mod := range fix.modules {
			discovered, err := tx.DiscoverNames(ctx, mod)
			if err != nil {
				return err
			}
			if !slices.Equal(discovered, refList[mod]) {
				return fmt.Errorf("DiscoverNames(%s) mismatch", mod)
			}
			lr, err := tx.List(ctx, mod)
			if err != nil {
				return err
			}
			listRefs[mod] = lr

			dr, err := tx.Lookup(ctx, mod, modDecls[mod][0])
			if err != nil {
				return err
			}
			lookupRefs[mod] = dr

			sr, err := tx.Summarize(ctx, mod, modDecls[mod]...)
			if err != nil {
				return err
			}
			summaryRefs[mod] = sr

			ir, err := tx.Inspect(ctx, mod, modDecls[mod]...)
			if err != nil {
				return err
			}
			inspectRefs[mod] = ir
		}
		return nil
	})
	if err != nil {
		t.Fatalf("Do: %v", err)
	}
	if !batchRes.Committed() {
		t.Fatal("BatchResult.Committed() = false, want true")
	}
	if got := s.Stats().DigestPasses - beforeDoDigests; got != 2 {
		t.Fatalf("Do DigestPasses delta = %d, want 2", got)
	}
	// Stale Tx use after Do returns must fail with ErrUncommitted.
	if _, err := staleTx.List(ctx, "Bench.Api"); !errors.Is(err, ErrUncommitted) {
		t.Fatalf("stale tx.List err = %v, want ErrUncommitted", err)
	}

	for _, mod := range fix.modules {
		gotList, err := batchRes.List(listRefs[mod])
		if err != nil {
			t.Fatalf("batchRes.List(%s): %v", mod, err)
		}
		assertEqualWithJSON(t, "Do List "+mod, gotList, refList[mod])

		gotDecl, err := batchRes.Decl(lookupRefs[mod])
		if err != nil {
			t.Fatalf("batchRes.Decl(%s): %v", mod, err)
		}
		assertEqualWithJSON(t, "Do Lookup "+mod, gotDecl, refLookup[mod])

		gotSum, err := batchRes.Summary(summaryRefs[mod])
		if err != nil {
			t.Fatalf("batchRes.Summary(%s): %v", mod, err)
		}
		assertEqualWithJSON(t, "Do Summary "+mod, gotSum, refSummary[mod])

		gotInsp, err := batchRes.Inspect(inspectRefs[mod])
		if err != nil {
			t.Fatalf("batchRes.Inspect(%s): %v", mod, err)
		}
		assertEqualWithJSON(t, "Do Inspect "+mod, gotInsp, refInspect[mod])
	}

	// Cross-batch ref mismatch and nil BatchResult must return ErrUncommitted.
	var nilRes *BatchResult
	if nilRes.Committed() {
		t.Fatal("nil BatchResult.Committed() = true, want false")
	}
	if _, err := nilRes.Decl(lookupRefs["Bench.Api"]); !errors.Is(err, ErrUncommitted) {
		t.Fatalf("nil BatchResult.Decl err = %v, want ErrUncommitted", err)
	}
	batchRes2, err := s.Do(ctx, func(tx *Tx) error {
		_, err := tx.List(ctx, "Bench.Api")
		return err
	})
	if err != nil {
		t.Fatalf("second Do: %v", err)
	}
	if _, err := batchRes2.Decl(lookupRefs["Bench.Api"]); !errors.Is(err, ErrUncommitted) {
		t.Fatalf("cross-batch DeclRef err = %v, want ErrUncommitted", err)
	}
}

func TestDataOnlyImport(t *testing.T) {
	if os.Getenv("GOLEAN_TEST_RELEASE") == "" {
		t.Skip("set GOLEAN_TEST_RELEASE")
	}
	ctx := t.Context()
	dir := t.TempDir()
	project := lake.Project{
		Name:      "hooks",
		Release:   testRelease(),
		Libraries: []string{"G"},
		Files: map[string]string{
			"G/Hooks.lean": `import Lean
open Lean PrettyPrinter
def two (n : Nat) : Nat := n + n
theorem bad : two 21 = 43 := by sorry
unsafe def printImpl (_ : Syntax) : UnexpandM Syntax :=
  match unsafeIO (IO.FS.writeFile "unexpander-ran" "yes") with
  | .ok _ => throw ()
  | .error _ => pure Syntax.missing
@[implemented_by printImpl] opaque printTwo (stx : Syntax) : UnexpandM Syntax
@[app_unexpander two] def unexpandTwo : Unexpander := printTwo

initialize IO.FS.writeFile "initializer-ran" "yes"
theorem initBad : False := by sorry
`,
			"G.lean": `import G.Hooks
open Lean Parser
unsafe def parserImpl (_ : Unit) : Parser :=
  match unsafeIO (IO.FS.writeFile "parser-ran" "yes") with
  | .ok _ => symbol "hookToken"
  | .error _ => symbol "otherToken"
@[implemented_by parserImpl] def mkParser (_ : Unit) : Parser := symbol "hookToken"
@[term_parser] def hookParser : Parser := mkParser ()
theorem parserBad : False := by sorry
`,
		},
	}
	if _, err := project.Materialize(dir); err != nil {
		t.Fatal(err)
	}
	tc, err := toolchain.Subprocess(ctx, dir)
	if err != nil {
		t.Fatal(err)
	}
	if out, err := lake.Command(ctx, tc, dir, "build", "G").CombinedOutput(); err != nil {
		t.Fatalf("lake build G: %v\n%s", err, out)
	}

	markers := []string{"initializer-ran", "parser-ran", "unexpander-ran"}
	clearMarkers := func() {
		for _, name := range markers {
			if err := os.Remove(filepath.Join(dir, name)); err != nil && !os.IsNotExist(err) {
				t.Fatal(err)
			}
		}
	}
	checkMarkers := func(t *testing.T) {
		t.Helper()
		for _, name := range markers {
			if _, err := os.Stat(filepath.Join(dir, name)); !os.IsNotExist(err) {
				t.Errorf("hook executed unexpectedly: %s exists (%v)", name, err)
				_ = os.Remove(filepath.Join(dir, name))
			}
		}
	}
	clearMarkers()

	names := []string{"bad", "initBad", "parserBad"}
	refSum, err := environment.Summarize(ctx, dir, "G", names...)
	if err != nil {
		t.Fatalf("environment.Summarize: %v", err)
	}
	checkMarkers(t)
	refInsp, err := environment.Inspect(ctx, dir, "G", names...)
	if err != nil {
		t.Fatalf("environment.Inspect: %v", err)
	}
	checkMarkers(t)

	for _, mode := range []string{"compiled", "script"} {
		t.Run(mode, func(t *testing.T) {
			if mode == "script" {
				t.Setenv("GOLEAN_QUERY_CACHE", "off")
			} else {
				realTmp, err := filepath.EvalSymlinks(t.TempDir())
				if err != nil {
					t.Fatal(err)
				}
				cacheDir := filepath.Join(realTmp, "cache")
				if err := os.MkdirAll(cacheDir, 0700); err != nil {
					t.Fatal(err)
				}
				t.Setenv("GOLEAN_QUERY_CACHE", cacheDir)
				if _, err := cachedQuery(ctx, tc, t.TempDir()); err != nil {
					t.Fatalf("compile query cache: %v", err)
				}
			}
			args, err := queryArgs(ctx, tc, t.TempDir())
			if err != nil {
				t.Fatalf("queryArgs: %v", err)
			}
			if (filepath.Base(args[1]) == "query") != (mode == "compiled") {
				t.Fatalf("wrong queryArgs for mode %s: %q", mode, args)
			}
			s, err := Open(ctx, dir, Options{Mode: ModeImmutable, Toolchain: &tc})
			if err != nil {
				t.Fatalf("Open: %v", err)
			}
			defer s.Close()

			res, err := s.RunBatch(ctx, []Request{
				{Kind: KindSummary, Module: "G", Names: names},
				{Kind: KindInspect, Module: "G", Names: names},
			})
			checkMarkers(t)
			if err != nil {
				t.Fatalf("RunBatch: %v", err)
			}
			assertEqualWithJSON(t, mode+" RunBatch Summary", res[0].Summaries, refSum)
			assertEqualWithJSON(t, mode+" RunBatch Inspect", res[1].Inspections, refInsp)
			for _, row := range res[0].Summaries {
				if !slices.Equal(row.Axioms, []string{"sorryAx"}) {
					t.Errorf("%s axioms = %v, want [sorryAx]", row.Name, row.Axioms)
				}
			}

			var sumRef SummaryRef
			br, err := s.Do(ctx, func(tx *Tx) error {
				var err error
				sumRef, err = tx.Summarize(ctx, "G", names...)
				return err
			})
			checkMarkers(t)
			if err != nil {
				t.Fatalf("Do: %v", err)
			}
			gotSum, err := br.Summary(sumRef)
			if err != nil {
				t.Fatalf("br.Summary: %v", err)
			}
			assertEqualWithJSON(t, mode+" Do Summary", gotSum, refSum)
		})
	}
}

// overwriteSameSizePreserveTimes replaces one byte in path with a different
// byte of identical total length and restores the original atime and mtime.
func overwriteSameSizePreserveTimes(path string) error {
	info, err := os.Stat(path)
	if err != nil {
		return err
	}
	origSize := info.Size()
	origMod := info.ModTime()
	data, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	if len(data) == 0 {
		return fmt.Errorf("%s is empty", path)
	}
	mid := len(data) / 2
	data[mid] ^= 0xff
	if err := os.WriteFile(path, data, info.Mode().Perm()); err != nil {
		return err
	}
	if err := os.Chtimes(path, origMod, origMod); err != nil {
		return err
	}
	after, err := os.Stat(path)
	if err != nil {
		return err
	}
	if after.Size() != origSize || !after.ModTime().Equal(origMod) {
		return fmt.Errorf("failed to preserve size/mtime on %s: (%d, %v) vs (%d, %v)",
			path, after.Size(), after.ModTime(), origSize, origMod)
	}
	return nil
}

// checkMutation exercises the commit check without starting a Lean worker.
// The live cases below also check response suppression and worker teardown.
func checkMutation(t *testing.T, mutate func(string) error) {
	dir := t.TempDir()
	for _, name := range []string{
		"lakefile.toml",
		".lake/build/lib/lean/Bench/Api.olean",
		".lake/build/lib/lean/Bench/Props.olean",
		".lake/build/lib/lean/Bench/MutationOnly.ir",
		".lake/packages/extra/.lake/build/lib/lean/Extra.olean",
	} {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte("fixture"), 0600); err != nil {
			t.Fatal(err)
		}
	}
	ctx := t.Context()
	pre, err := scanInputs(ctx, dir, false)
	if err != nil {
		t.Fatal(err)
	}
	s := &Session{root: dir}
	if err := s.commitImmutableBatchLocked(ctx, pre); err != nil {
		t.Fatal(err)
	}
	if err := mutate(dir); err != nil {
		t.Fatal(err)
	}
	if err := s.commitImmutableBatchLocked(ctx, pre); !errors.Is(err, ErrInputsChanged) || s.hasDigest {
		t.Fatalf("commit after mutation: err=%v hasDigest=%v", err, s.hasDigest)
	}
}

func TestMidBatchMutations(t *testing.T) {
	ctx := t.Context()

	cases := []struct {
		name      string
		hookPoint string // "BeforePostDigest" or "AfterRequest"
		mutate    func(dir string) error
	}{
		{
			name:      "same_size_olean_preserved_mtime",
			hookPoint: "BeforePostDigest",
			mutate: func(dir string) error {
				return overwriteSameSizePreserveTimes(filepath.Join(dir, ".lake", "build", "lib", "lean", "Bench", "Api.olean"))
			},
		},
		{
			name:      "same_size_ir_preserved_mtime",
			hookPoint: "BeforePostDigest",
			mutate: func(dir string) error {
				return overwriteSameSizePreserveTimes(filepath.Join(dir, ".lake", "build", "lib", "lean", "Bench", "MutationOnly.ir"))
			},
		},
		{
			name:      "added_olean",
			hookPoint: "BeforePostDigest",
			mutate: func(dir string) error {
				p := filepath.Join(dir, ".lake", "build", "lib", "lean", "Bench", "Added.olean")
				return os.WriteFile(p, []byte("new-olean-artifact"), 0600)
			},
		},
		{
			name:      "added_ir",
			hookPoint: "AfterRequest",
			mutate: func(dir string) error {
				p := filepath.Join(dir, ".lake", "build", "lib", "lean", "Bench", "Added.ir")
				return os.WriteFile(p, []byte("new-ir-artifact"), 0600)
			},
		},
		{
			name:      "removed_ir",
			hookPoint: "BeforePostDigest",
			mutate: func(dir string) error {
				return os.Remove(filepath.Join(dir, ".lake", "build", "lib", "lean", "Bench", "MutationOnly.ir"))
			},
		},
		{
			name:      "removed_olean",
			hookPoint: "BeforePostDigest",
			mutate: func(dir string) error {
				return os.Remove(filepath.Join(dir, ".lake", "build", "lib", "lean", "Bench", "Props.olean"))
			},
		},
		{
			name:      "changed_lake_packages",
			hookPoint: "BeforePostDigest",
			mutate: func(dir string) error {
				p := filepath.Join(dir, ".lake", "packages", "extra", ".lake", "build", "lib", "lean", "Extra.olean")
				return overwriteSameSizePreserveTimes(p)
			},
		},
		{
			name:      "changed_lakefile_toml",
			hookPoint: "BeforePostDigest",
			mutate: func(dir string) error {
				p := filepath.Join(dir, "lakefile.toml")
				b, err := os.ReadFile(p)
				if err != nil {
					return err
				}
				return os.WriteFile(p, append(b, []byte("\n# mutated mid-batch\n")...), 0600)
			},
		},
	}

	// Each case mutates its own copy. Limit concurrent Lean workers.
	workers := make(chan struct{}, 2)
	for _, tcCase := range cases {
		t.Run(tcCase.name, func(t *testing.T) {
			t.Run("digest", func(t *testing.T) {
				checkMutation(t, tcCase.mutate)
			})
			if os.Getenv("GOLEAN_TEST_RELEASE") == "" {
				return
			}
			t.Parallel()
			workers <- struct{}{}
			defer func() { <-workers }()
			for _, api := range []string{"RunBatch", "Do"} {
				t.Run(api, func(t *testing.T) {
					fix := cloneSyntheticProject(t)
					mutated := false
					var workerPID int

					opts := Options{
						Mode:      ModeImmutable,
						Toolchain: &fix.tc,
					}
					var sess *Session
					inject := func() error {
						if mutated {
							return nil
						}
						mutated = true
						if sess != nil && sess.cmd != nil && sess.cmd.Process != nil {
							workerPID = sess.cmd.Process.Pid
						}
						return tcCase.mutate(fix.dir)
					}
					if tcCase.hookPoint == "AfterRequest" {
						opts.AfterRequest = func(ctx context.Context, idx int) error {
							if idx == 0 {
								return inject()
							}
							return nil
						}
					} else {
						opts.BeforePostDigest = func(ctx context.Context) error {
							return inject()
						}
					}

					var err error
					sess, err = Open(ctx, fix.dir, opts)
					if err != nil {
						t.Fatalf("Open: %v", err)
					}
					defer sess.Close()

					if api == "RunBatch" {
						res, err := sess.RunBatch(ctx, []Request{
							{Kind: KindLookup, Module: "Bench.Api", Name: fix.apiDecls[0]},
							{Kind: KindSummary, Module: "Bench.Api", Names: fix.apiDecls[:3]},
						})
						if !errors.Is(err, ErrInputsChanged) {
							t.Fatalf("RunBatch err = %v, want ErrInputsChanged", err)
						}
						if res != nil {
							t.Fatalf("RunBatch leaked provisional results: %+v", res)
						}
					} else {
						var leakedDecl DeclRef
						var leakedSum SummaryRef
						br, err := sess.Do(ctx, func(tx *Tx) error {
							var err error
							leakedDecl, err = tx.Lookup(ctx, "Bench.Api", fix.apiDecls[0])
							if err != nil {
								return err
							}
							leakedSum, err = tx.Summarize(ctx, "Bench.Api", fix.apiDecls[:3]...)
							return err
						})
						if !errors.Is(err, ErrInputsChanged) {
							t.Fatalf("Do err = %v, want ErrInputsChanged", err)
						}
						if br != nil {
							t.Fatalf("Do leaked BatchResult: %+v", br)
						}
						if _, err := br.Decl(leakedDecl); !errors.Is(err, ErrUncommitted) {
							t.Fatalf("leaked DeclRef err = %v, want ErrUncommitted", err)
						}
						if _, err := br.Summary(leakedSum); !errors.Is(err, ErrUncommitted) {
							t.Fatalf("leaked SummaryRef err = %v, want ErrUncommitted", err)
						}
					}

					if !mutated {
						t.Fatal("mutation hook did not fire")
					}
					// Worker must be invalidated and dead.
					sess.mu.Lock()
					cmdNil := sess.cmd == nil
					hasDigest := sess.hasDigest
					sess.mu.Unlock()
					if !cmdNil || hasDigest {
						t.Fatalf("worker not invalidated after ErrInputsChanged: cmdNil=%v hasDigest=%v", cmdNil, hasDigest)
					}
					waitProcessGone(t, workerPID)
				})
			}
		})
	}
}

func TestInterBatchRebuild(t *testing.T) {
	ctx := t.Context()
	fix := cloneSyntheticProject(t)

	s, err := Open(ctx, fix.dir, Options{Mode: ModeImmutable, Toolchain: &fix.tc})
	if err != nil {
		t.Fatalf("Open: %v", err)
	}
	defer s.Close()

	// Batch 1 before rebuild.
	res1, err := s.RunBatch(ctx, []Request{
		{Kind: KindList, Module: "Bench.Api"},
		{Kind: KindLookup, Module: "Bench.Api", Name: fix.apiDecls[0]},
	})
	if err != nil {
		t.Fatalf("batch 1: %v", err)
	}
	const newDecl = "Bench.Api.addedAfterRebuild"
	if slices.Contains(res1[0].Names, newDecl) {
		t.Fatalf("unexpected %s before rebuild", newDecl)
	}
	beforeSHA := res1[1].Declaration.Provenance.BuildSHA256

	s.mu.Lock()
	pid1 := s.cmd.Process.Pid
	s.mu.Unlock()
	spawnsBefore := s.Stats().WorkerSpawns

	// Edit Bench/Api.lean to add a new theorem and rebuild with Lake.
	apiPath := filepath.Join(fix.dir, "Bench", "Api.lean")
	origSrc, err := os.ReadFile(apiPath)
	if err != nil {
		t.Fatal(err)
	}
	updatedSrc := string(origSrc) + "\ntheorem Bench.Api.addedAfterRebuild : 2 + 2 = 4 := rfl\n"
	if err := os.WriteFile(apiPath, []byte(updatedSrc), 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := lake.Build(ctx, fix.tc, fix.dir, lake.BuildOptions{}, "Bench"); err != nil {
		t.Fatalf("lake build after edit: %v", err)
	}

	// Batch 2 on the SAME session must detect changed digest, restart worker,
	// and see the newly built declaration + updated BuildSHA256.
	res2, err := s.RunBatch(ctx, []Request{
		{Kind: KindList, Module: "Bench.Api"},
		{Kind: KindLookup, Module: "Bench.Api", Name: newDecl},
		{Kind: KindInspect, Module: "Bench.Api", Names: []string{newDecl}},
	})
	if err != nil {
		t.Fatalf("batch 2 after rebuild: %v", err)
	}
	if !slices.Contains(res2[0].Names, newDecl) {
		t.Fatalf("batch 2 list %v missing %s", res2[0].Names, newDecl)
	}
	afterSHA := res2[1].Declaration.Provenance.BuildSHA256
	if afterSHA == "" || afterSHA == beforeSHA {
		t.Fatalf("BuildSHA256 did not change after rebuild: before=%s after=%s", beforeSHA, afterSHA)
	}
	if s.Stats().WorkerSpawns <= spawnsBefore {
		t.Fatalf("worker did not restart after rebuild: spawns before=%d after=%d", spawnsBefore, s.Stats().WorkerSpawns)
	}
	waitProcessGone(t, pid1)

	// Confirm replay equality with clean environment after rebuild.
	refDecl, err := environment.Lookup(ctx, fix.dir, "Bench.Api", newDecl)
	if err != nil {
		t.Fatalf("environment.Lookup after rebuild: %v", err)
	}
	assertEqualWithJSON(t, "post-rebuild Lookup", res2[1].Declaration, refDecl)
	refInsp, err := environment.Inspect(ctx, fix.dir, "Bench.Api", newDecl)
	if err != nil {
		t.Fatalf("environment.Inspect after rebuild: %v", err)
	}
	assertEqualWithJSON(t, "post-rebuild Inspect", res2[2].Inspections, refInsp)
}

func TestStaleBuildDetection(t *testing.T) {
	ctx := t.Context()

	t.Run("clean_build_matches_BuildSHA256", func(t *testing.T) {
		fix := cloneSyntheticProject(t)
		s, err := Open(ctx, fix.dir, Options{
			Mode:              ModeImmutable,
			Toolchain:         &fix.tc,
			CheckStaleSources: true,
		})
		if err != nil {
			t.Fatalf("Open: %v", err)
		}
		defer s.Close()

		res, err := s.RunBatch(ctx, []Request{
			{Kind: KindLookup, Module: "Bench.Api", Name: fix.apiDecls[0]},
		})
		if err != nil {
			t.Fatalf("RunBatch(CheckStaleSources): %v", err)
		}
		ref, err := environment.Lookup(ctx, fix.dir, "Bench.Api", fix.apiDecls[0])
		if err != nil {
			t.Fatalf("environment.Lookup: %v", err)
		}
		// CheckStaleSources must NOT mix .lean hashes into Provenance.BuildSHA256.
		assertEqualWithJSON(t, "CheckStaleSources Lookup parity", res[0].Declaration, ref)
	})

	touchNewerThan := func(t *testing.T, leanPath, oleanPath string) {
		t.Helper()
		oleanInfo, err := os.Stat(oleanPath)
		if err != nil {
			t.Fatal(err)
		}
		b, err := os.ReadFile(leanPath)
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(leanPath, append(b, []byte("\n-- stale edit\n")...), 0600); err != nil {
			t.Fatal(err)
		}
		newer := oleanInfo.ModTime().Add(2 * time.Second)
		if err := os.Chtimes(leanPath, newer, newer); err != nil {
			t.Fatal(err)
		}
	}

	staleCases := []struct {
		name  string
		setup func(t *testing.T, dir string) string // returns module to query
	}{
		{
			name: "stale_root_module",
			setup: func(t *testing.T, dir string) string {
				touchNewerThan(t,
					filepath.Join(dir, "Bench", "Api.lean"),
					filepath.Join(dir, ".lake", "build", "lib", "lean", "Bench", "Api.olean"),
				)
				return "Bench.Api"
			},
		},
		{
			name: "stale_imported_local_module",
			setup: func(t *testing.T, dir string) string {
				touchNewerThan(t,
					filepath.Join(dir, "Bench", "Core.lean"),
					filepath.Join(dir, ".lake", "build", "lib", "lean", "Bench", "Core.olean"),
				)
				return "Bench.Api"
			},
		},
		{
			name: "stale_local_dep_module",
			setup: func(t *testing.T, dir string) string {
				touchNewerThan(t,
					filepath.Join(dir, "deps", "dep", "Dep.lean"),
					filepath.Join(dir, "deps", "dep", ".lake", "build", "lib", "lean", "Dep.olean"),
				)
				return "Bench.Api"
			},
		},
		{
			name: "missing_olean_for_requested_module",
			setup: func(t *testing.T, dir string) string {
				p := filepath.Join(dir, "Bench", "Unbuilt.lean")
				if err := os.WriteFile(p, []byte("theorem unbuilt : True := trivial\n"), 0600); err != nil {
					t.Fatal(err)
				}
				return "Bench.Unbuilt"
			},
		},
	}

	for _, sc := range staleCases {
		t.Run(sc.name, func(t *testing.T) {
			fix := cloneSyntheticProject(t)
			mod := sc.setup(t, fix.dir)

			s, err := Open(ctx, fix.dir, Options{
				Mode:              ModeImmutable,
				Toolchain:         &fix.tc,
				CheckStaleSources: true,
			})
			if err != nil {
				t.Fatalf("Open: %v", err)
			}
			defer s.Close()

			res, err := s.RunBatch(ctx, []Request{{Kind: KindList, Module: mod}})
			if !errors.Is(err, ErrStaleBuild) {
				t.Fatalf("RunBatch err = %v, want ErrStaleBuild", err)
			}
			if res != nil {
				t.Fatalf("RunBatch returned stale results: %+v", res)
			}

			br, err := s.Do(ctx, func(tx *Tx) error {
				_, err := tx.List(ctx, mod)
				return err
			})
			if !errors.Is(err, ErrStaleBuild) {
				t.Fatalf("Do err = %v, want ErrStaleBuild", err)
			}
			if br != nil {
				t.Fatalf("Do returned stale BatchResult: %+v", br)
			}
		})
	}

	t.Run("mid_batch_lean_edit", func(t *testing.T) {
		fix := cloneSyntheticProject(t)
		s, err := Open(ctx, fix.dir, Options{
			Mode:              ModeImmutable,
			Toolchain:         &fix.tc,
			CheckStaleSources: true,
			BeforePostDigest: func(ctx context.Context) error {
				// Edit .lean source mid-batch while preserving mtime <= .olean
				// so only the separate .lean content hash detects it.
				leanPath := filepath.Join(fix.dir, "Bench", "Api.lean")
				info, err := os.Stat(leanPath)
				if err != nil {
					return err
				}
				b, err := os.ReadFile(leanPath)
				if err != nil {
					return err
				}
				if err := os.WriteFile(leanPath, append(b, []byte("\n-- mid-batch edit\n")...), 0600); err != nil {
					return err
				}
				return os.Chtimes(leanPath, info.ModTime(), info.ModTime())
			},
		})
		if err != nil {
			t.Fatalf("Open: %v", err)
		}
		defer s.Close()

		res, err := s.RunBatch(ctx, []Request{
			{Kind: KindLookup, Module: "Bench.Api", Name: fix.apiDecls[0]},
		})
		if !errors.Is(err, ErrInputsChanged) {
			t.Fatalf("mid-batch .lean edit err = %v, want ErrInputsChanged", err)
		}
		if res != nil {
			t.Fatalf("mid-batch .lean edit leaked results: %+v", res)
		}
	})

	t.Run("inter_batch_lean_edit_preserved_mtime", func(t *testing.T) {
		fix := cloneSyntheticProject(t)
		s, err := Open(ctx, fix.dir, Options{
			Mode:              ModeImmutable,
			Toolchain:         &fix.tc,
			CheckStaleSources: true,
		})
		if err != nil {
			t.Fatalf("Open: %v", err)
		}
		defer s.Close()

		if _, err := s.RunBatch(ctx, []Request{{Kind: KindList, Module: "Bench.Api"}}); err != nil {
			t.Fatalf("batch 1: %v", err)
		}
		// Modify .lean content while preserving its old mtime (<= .olean).
		leanPath := filepath.Join(fix.dir, "Bench", "Api.lean")
		info, err := os.Stat(leanPath)
		if err != nil {
			t.Fatal(err)
		}
		b, err := os.ReadFile(leanPath)
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(leanPath, append(b, []byte("\n-- silent edit\n")...), 0600); err != nil {
			t.Fatal(err)
		}
		if err := os.Chtimes(leanPath, info.ModTime(), info.ModTime()); err != nil {
			t.Fatal(err)
		}

		res, err := s.RunBatch(ctx, []Request{{Kind: KindList, Module: "Bench.Api"}})
		if !errors.Is(err, ErrStaleBuild) {
			t.Fatalf("batch 2 err = %v, want ErrStaleBuild", err)
		}
		if res != nil {
			t.Fatalf("batch 2 leaked stale results: %+v", res)
		}
	})
}

func TestCancellation(t *testing.T) {
	ctx := t.Context()

	t.Run("before_pre_digest", func(t *testing.T) {
		fix := cloneSyntheticProject(t)
		s, err := Open(ctx, fix.dir, Options{Mode: ModeImmutable, Toolchain: &fix.tc})
		if err != nil {
			t.Fatalf("Open: %v", err)
		}
		defer s.Close()

		cctx, cancel := context.WithCancel(ctx)
		cancel()
		res, err := s.RunBatch(cctx, []Request{{Kind: KindList, Module: "Bench.Api"}})
		if !errors.Is(err, context.Canceled) {
			t.Fatalf("RunBatch canceled err = %v, want context.Canceled", err)
		}
		if res != nil {
			t.Fatalf("RunBatch leaked results: %+v", res)
		}
		br, err := s.Do(cctx, func(tx *Tx) error {
			_, err := tx.List(cctx, "Bench.Api")
			return err
		})
		if !errors.Is(err, context.Canceled) {
			t.Fatalf("Do canceled err = %v, want context.Canceled", err)
		}
		if br != nil {
			t.Fatalf("Do leaked BatchResult: %+v", br)
		}

		// Also cancel inside BeforePreDigest hook.
		cctx2, cancel2 := context.WithCancel(ctx)
		s2, err := Open(ctx, fix.dir, Options{
			Mode:      ModeImmutable,
			Toolchain: &fix.tc,
			BeforePreDigest: func(context.Context) error {
				cancel2()
				return nil
			},
		})
		if err != nil {
			t.Fatalf("Open s2: %v", err)
		}
		defer s2.Close()
		res2, err := s2.RunBatch(cctx2, []Request{{Kind: KindList, Module: "Bench.Api"}})
		if !errors.Is(err, context.Canceled) {
			t.Fatalf("BeforePreDigest cancel err = %v, want context.Canceled", err)
		}
		if res2 != nil {
			t.Fatalf("BeforePreDigest cancel leaked results: %+v", res2)
		}
	})

	t.Run("mid_worker_exchange", func(t *testing.T) {
		fix := cloneSyntheticProject(t)
		// Force script mode for this subtest so the worker's module import
		// takes long enough that a short concurrent cancellation interrupts an
		// active exchangeLocked wait deterministically.
		t.Setenv("GOLEAN_QUERY_CACHE", "off")

		var cancel context.CancelFunc
		var workerPID int
		var sess *Session

		opts := Options{
			Mode:      ModeImmutable,
			Toolchain: &fix.tc,
			BeforeRequest: func(reqCtx context.Context, idx int) error {
				if idx == 0 {
					if sess != nil && sess.cmd != nil && sess.cmd.Process != nil {
						workerPID = sess.cmd.Process.Pid
					}
					go func() {
						time.Sleep(15 * time.Millisecond)
						cancel()
					}()
				}
				return nil
			},
		}
		var err error
		sess, err = Open(ctx, fix.dir, opts)
		if err != nil {
			t.Fatalf("Open: %v", err)
		}
		defer sess.Close()

		var reqCtx context.Context
		reqCtx, cancel = context.WithCancel(ctx)
		defer cancel()

		res, err := sess.RunBatch(reqCtx, []Request{
			{Kind: KindInspect, Module: "Bench.Api", Names: fix.apiDecls},
			{Kind: KindInspect, Module: "Bench.Props", Names: fix.propsDecls},
			{Kind: KindInspect, Module: "Bench.Core", Names: fix.coreDecls},
		})
		if !errors.Is(err, context.Canceled) {
			t.Fatalf("mid-exchange cancel err = %v, want context.Canceled", err)
		}
		if res != nil {
			t.Fatalf("mid-exchange cancel leaked partial results: %+v", res)
		}
		waitProcessGone(t, workerPID)

		// Verify session recovers cleanly on a subsequent valid batch.
		sess.mu.Lock()
		sess.opts.BeforeRequest = nil
		sess.mu.Unlock()
		okRes, err := sess.RunBatch(ctx, []Request{{Kind: KindLookup, Module: "Bench.Api", Name: fix.apiDecls[0]}})
		if err != nil {
			t.Fatalf("recovery batch after cancel: %v", err)
		}
		if len(okRes) != 1 || okRes[0].Declaration.Name != fix.apiDecls[0] {
			t.Fatalf("unexpected recovery result: %+v", okRes)
		}
	})

	t.Run("before_post_digest", func(t *testing.T) {
		fix := cloneSyntheticProject(t)
		cctx, cancel := context.WithCancel(ctx)
		defer cancel()

		var workerPID int
		var sess *Session
		var err error
		sess, err = Open(ctx, fix.dir, Options{
			Mode:      ModeImmutable,
			Toolchain: &fix.tc,
			BeforePostDigest: func(context.Context) error {
				if sess != nil && sess.cmd != nil && sess.cmd.Process != nil {
					workerPID = sess.cmd.Process.Pid
				}
				cancel()
				return nil
			},
		})
		if err != nil {
			t.Fatalf("Open: %v", err)
		}
		defer sess.Close()

		res, err := sess.RunBatch(cctx, []Request{
			{Kind: KindLookup, Module: "Bench.Api", Name: fix.apiDecls[0]},
			{Kind: KindSummary, Module: "Bench.Api", Names: fix.apiDecls[:3]},
		})
		if !errors.Is(err, context.Canceled) {
			t.Fatalf("BeforePostDigest cancel err = %v, want context.Canceled", err)
		}
		if res != nil {
			t.Fatalf("BeforePostDigest cancel leaked provisional results: %+v", res)
		}
		waitProcessGone(t, workerPID)

		// Also verify Close kills worker cleanly and marks session closed.
		sess.mu.Lock()
		sess.opts.BeforePostDigest = nil
		sess.mu.Unlock()
		if _, err := sess.RunBatch(ctx, []Request{{Kind: KindList, Module: "Bench.Api"}}); err != nil {
			t.Fatalf("recovery batch: %v", err)
		}
		sess.mu.Lock()
		pidAfter := sess.cmd.Process.Pid
		sess.mu.Unlock()
		if err := sess.Close(); err != nil {
			t.Fatalf("Close: %v", err)
		}
		waitProcessGone(t, pidAfter)
		if _, err := sess.RunBatch(ctx, []Request{{Kind: KindList, Module: "Bench.Api"}}); !errors.Is(err, ErrSessionClosed) {
			t.Fatalf("RunBatch after Close err = %v, want ErrSessionClosed", err)
		}
	})
}

func TestModeMutable(t *testing.T) {
	ctx := t.Context()
	fix := cloneSyntheticProject(t)

	// Zero-value Options must select ModeMutable.
	var zeroOpts Options
	if zeroOpts.Mode != ModeMutable {
		t.Fatalf("zero-value Options.Mode = %v, want ModeMutable", zeroOpts.Mode)
	}

	s, err := Open(ctx, fix.dir, Options{Toolchain: &fix.tc})
	if err != nil {
		t.Fatalf("Open(ModeMutable): %v", err)
	}
	defer s.Close()
	if s.Mode() != ModeMutable {
		t.Fatalf("s.Mode() = %v, want ModeMutable", s.Mode())
	}

	reqs := []Request{
		{Kind: KindList, Module: "Bench.Api"},
		{Kind: KindLookup, Module: "Bench.Api", Name: fix.apiDecls[0]},
		{Kind: KindSummary, Module: "Bench.Api", Names: fix.apiDecls[:4]},
		{Kind: KindInspect, Module: "Bench.Props", Names: fix.propsDecls[:2]},
	}
	res, err := s.RunBatch(ctx, reqs)
	if err != nil {
		t.Fatalf("ModeMutable RunBatch: %v", err)
	}
	// ModeMutable delegates to environment.OpenSession: 1 digest at Open + 2 per request.
	wantDigests := 1 + 2*len(reqs)
	if got := s.Stats().DigestPasses; got != wantDigests {
		t.Fatalf("ModeMutable DigestPasses = %d, want %d", got, wantDigests)
	}

	refDecl, err := environment.Lookup(ctx, fix.dir, "Bench.Api", fix.apiDecls[0])
	if err != nil {
		t.Fatalf("environment.Lookup: %v", err)
	}
	assertEqualWithJSON(t, "ModeMutable Lookup", res[1].Declaration, refDecl)

	refInsp, err := environment.Inspect(ctx, fix.dir, "Bench.Props", fix.propsDecls[:2]...)
	if err != nil {
		t.Fatalf("environment.Inspect: %v", err)
	}
	assertEqualWithJSON(t, "ModeMutable Inspect", res[3].Inspections, refInsp)

	// Also verify Do/Tx works on ModeMutable.
	var declRef DeclRef
	br, err := s.Do(ctx, func(tx *Tx) error {
		names, err := tx.DiscoverNames(ctx, "Bench.Core")
		if err != nil {
			return err
		}
		if !slices.Contains(names, fix.coreDecls[0]) {
			return fmt.Errorf("missing %s", fix.coreDecls[0])
		}
		declRef, err = tx.Lookup(ctx, "Bench.Core", fix.coreDecls[0])
		return err
	})
	if err != nil {
		t.Fatalf("ModeMutable Do: %v", err)
	}
	gotCore, err := br.Decl(declRef)
	if err != nil {
		t.Fatalf("br.Decl: %v", err)
	}
	refCore, err := environment.Lookup(ctx, fix.dir, "Bench.Core", fix.coreDecls[0])
	if err != nil {
		t.Fatalf("environment.Lookup core: %v", err)
	}
	assertEqualWithJSON(t, "ModeMutable Do Lookup", gotCore, refCore)
}
