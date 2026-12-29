package proofstate_test

import (
	"context"
	"errors"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/tmc/golean/exp/internal/axioms"
	"github.com/tmc/golean/exp/proofstate"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

func buildFixtureProject(t *testing.T, release string) (string, toolchain.Toolchain) {
	t.Helper()
	if os.Getenv("GOLEAN_TEST_RELEASE") != release && os.Getenv("GOLEAN_BENCH_PROOFSTATE") != "1" {
		t.Skip("set GOLEAN_TEST_RELEASE=" + release)
	}
	ctx := t.Context()
	root := t.TempDir()
	files := map[string]string{
		"lean-toolchain": "leanprover/lean4:" + release + "\n",
		"lakefile.toml":  "name = \"demo\"\n[[lean_lib]]\nname = \"Base\"\n[[lean_lib]]\nname = \"Demo\"\n",
		"Base.lean": `axiom customFact : True
theorem sorryLemma : False := by sorry
theorem baseComm (a b : Nat) : a + b = b + a := by omega
`,
		"Demo.lean": `import Base
theorem demoFact : True := customFact
def double (n : Nat) : Nat := n + n
namespace Helper
theorem helperComm (a b : Nat) : a + b = b + a := Nat.add_comm a b
end Helper
def slowTree : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => slowTree n (acc * 2 + 1) + slowTree n (acc * 2 + 2)
`,
	}
	for name, content := range files {
		if err := os.WriteFile(filepath.Join(root, name), []byte(content), 0600); err != nil {
			t.Fatalf("write %s: %v", name, err)
		}
	}
	tc, err := toolchain.Subprocess(ctx, root)
	if err != nil {
		t.Fatalf("Lean %s not available: %v", release, err)
	}
	if res, err := lake.Build(ctx, tc, root, lake.BuildOptions{}, "Demo"); err != nil {
		t.Fatalf("lake build (%s): %v %+v", release, err, res)
	}
	return root, tc
}

func TestLiveSession_TryManyIsolationAndReplay(t *testing.T) {
	ctx := t.Context()
	root, tc := buildFixtureProject(t, "v4.37.1")

	sess, err := proofstate.Open(ctx, root, proofstate.OpenOptions{
		Modules:       []string{"Demo"},
		SourceVersion: "test-v1",
		UseCache:      true,
		Toolchain:     &tc,
	})
	if err != nil {
		t.Fatalf("Open: %v", err)
	}
	defer sess.Close()

	binding := sess.Binding()
	if binding.Toolchain.Release != "v4.37.1" || binding.BuildSHA256 == "" || binding.SourcesSHA256 == "" {
		t.Fatalf("incomplete binding: %+v", binding)
	}
	if binding.SourceVersion != "test-v1" || !slices.Equal(binding.Modules, []string{"Demo"}) {
		t.Fatalf("unexpected binding metadata: %+v", binding)
	}

	const stmt = "∀ (a b : Nat), a + b = b + a ∧ a + 0 = a"
	st, err := sess.StartGoal(ctx, stmt)
	if err != nil {
		t.Fatalf("StartGoal: %v", err)
	}
	if st.ID == "" || st.Depth != 0 || st.Complete || st.HasSorry || len(st.Goals) != 1 {
		t.Fatalf("unexpected initial state: %+v", st)
	}
	rootGoal := st.Goals[0]
	if rootGoal.MVarID == "" || rootGoal.Target == "" {
		t.Fatalf("incomplete root goal: %+v", rootGoal)
	}

	tactics := []string{
		"skip",
		"intro a b",
		"intro a b; constructor",
		"intro a b; exact ⟨Nat.add_comm a b, Nat.add_zero a⟩",
		"intro a b; omega",
		"intro a b; constructor\n· omega\n· rfl",
		"exact Nat.zero",
		"nonexistent_tactic_xyz",
		"sorry",
		"intro a b; let c := a + b; constructor",
	}
	results, err := sess.TryMany(ctx, st.ID, tactics, proofstate.Budget{})
	if err != nil {
		t.Fatalf("TryMany: %v", err)
	}
	if len(results) != len(tactics) {
		t.Fatalf("got %d results, want %d", len(results), len(tactics))
	}

	// 0: skip -> OK, no progress, not complete.
	if !results[0].OK || results[0].Progress || results[0].State == nil || results[0].State.Complete {
		t.Fatalf("skip result mismatch: %+v", results[0])
	}
	// 1: intro a b -> OK, progress, 1 goal with 2 hypotheses.
	if !results[1].OK || !results[1].Progress || results[1].State == nil || results[1].State.Complete {
		t.Fatalf("intro result mismatch: %+v", results[1])
	}
	if len(results[1].State.Goals) != 1 || len(results[1].State.Goals[0].Hyps) != 2 {
		t.Fatalf("expected 1 goal with 2 hyps, got %+v", results[1].State.Goals)
	}
	h0 := results[1].State.Goals[0].Hyps[0]
	if h0.FVarID == "" || h0.UserName != "a" || h0.Type != "Nat" || h0.IsLet {
		t.Fatalf("unexpected hypothesis 0: %+v", h0)
	}
	// 2: intro a b; constructor -> OK, progress, 2 goals.
	if !results[2].OK || !results[2].Progress || results[2].State == nil || len(results[2].State.Goals) != 2 {
		t.Fatalf("constructor result mismatch: %+v", results[2])
	}
	// 3, 4, 5: closing tactics -> OK, progress, complete, no sorry.
	for _, idx := range []int{3, 4, 5} {
		r := results[idx]
		if !r.OK || !r.Progress || r.State == nil || !r.State.Complete || r.State.HasSorry {
			t.Fatalf("closing tactic %d (%q) mismatch: %+v", idx, tactics[idx], r)
		}
	}
	// 6, 7: failing tactics -> !OK, !Progress, Error != "".
	for _, idx := range []int{6, 7} {
		r := results[idx]
		if r.OK || r.Progress || r.State != nil || r.Error == "" {
			t.Fatalf("failing tactic %d (%q) mismatch: %+v", idx, tactics[idx], r)
		}
	}
	// 8: sorry -> OK, complete, HasSorry == true.
	if !results[8].OK || results[8].State == nil || !results[8].State.Complete || !results[8].State.HasSorry {
		t.Fatalf("sorry result mismatch: %+v", results[8])
	}
	// 9: let-binding hypothesis check.
	if !results[9].OK || results[9].State == nil || len(results[9].State.Goals) != 2 {
		t.Fatalf("let result mismatch: %+v", results[9])
	}
	foundLet := false
	for _, h := range results[9].State.Goals[0].Hyps {
		if h.UserName == "c" && h.IsLet && h.Value != nil && *h.Value != "" {
			foundLet = true
		}
	}
	if !foundLet {
		t.Fatalf("expected let hypothesis c with value, got %+v", results[9].State.Goals[0].Hyps)
	}

	// Verify strict sibling isolation: root state is completely unchanged!
	rootAfter, err := sess.Goals(ctx, st.ID)
	if err != nil {
		t.Fatalf("Goals(root) after TryMany: %v", err)
	}
	if rootAfter.Complete || rootAfter.HasSorry || len(rootAfter.Goals) != 1 ||
		rootAfter.Goals[0].MVarID != rootGoal.MVarID || rootAfter.Goals[0].Target != rootGoal.Target ||
		len(rootAfter.Goals[0].Hyps) != 0 {
		t.Fatalf("root state mutated after TryMany: before=%+v after=%+v", rootGoal, rootAfter)
	}

	// Multi-step proof from branch 1 ("intro a b") to verify Script & intermediate Release.
	step2, err := sess.Try(ctx, results[1].State.ID, "constructor", proofstate.Budget{})
	if err != nil || !step2.OK || step2.State == nil || len(step2.State.Goals) != 2 {
		t.Fatalf("step2 constructor: err=%v res=%+v", err, step2)
	}
	step3, err := sess.Try(ctx, step2.State.ID, "omega", proofstate.Budget{})
	if err != nil || !step3.OK || step3.State == nil || len(step3.State.Goals) != 1 {
		t.Fatalf("step3 omega: err=%v res=%+v", err, step3)
	}
	step4, err := sess.Try(ctx, step3.State.ID, "rfl", proofstate.Budget{})
	if err != nil || !step4.OK || step4.State == nil || !step4.State.Complete || step4.State.HasSorry {
		t.Fatalf("step4 rfl: err=%v res=%+v", err, step4)
	}

	// Fork, Restore, Release.
	forkID, err := sess.Fork(ctx, st.ID)
	if err != nil {
		t.Fatalf("Fork: %v", err)
	}
	restoredFork, err := sess.Restore(ctx, forkID)
	if err != nil || len(restoredFork.Goals) != 1 || restoredFork.Goals[0].MVarID != rootGoal.MVarID {
		t.Fatalf("Restore(fork): err=%v st=%+v", err, restoredFork)
	}

	// Release root + intermediate handles; verify released handles return ErrStaleState
	// while forkID and step4.State.ID remain valid with full Script!
	if err := sess.Release(ctx, st.ID, results[1].State.ID, step2.State.ID, step3.State.ID); err != nil {
		t.Fatalf("Release: %v", err)
	}
	if _, err := sess.Goals(ctx, st.ID); !errors.Is(err, proofstate.ErrStaleState) {
		t.Fatalf("Goals(released) = %v, want ErrStaleState", err)
	}
	if _, err := sess.Restore(ctx, st.ID); !errors.Is(err, proofstate.ErrStaleState) {
		t.Fatalf("Restore(released) = %v, want ErrStaleState", err)
	}
	if _, err := sess.Try(ctx, st.ID, "skip", proofstate.Budget{}); !errors.Is(err, proofstate.ErrStaleState) {
		t.Fatalf("Try(released) = %v, want ErrStaleState", err)
	}
	if _, err := sess.Goals(ctx, "invalid-handle"); !errors.Is(err, proofstate.ErrInvalidHandle) {
		t.Fatalf("Goals(invalid) = %v, want ErrInvalidHandle", err)
	}

	// Fork remains alive after original handle was released.
	if stFork, err := sess.Goals(ctx, forkID); err != nil || len(stFork.Goals) != 1 {
		t.Fatalf("fork broken after parent release: err=%v st=%+v", err, stFork)
	}

	gotScript, err := sess.Script(step4.State.ID)
	if err != nil {
		t.Fatalf("Script: %v", err)
	}
	wantScript := []string{"intro a b", "constructor", "omega", "rfl"}
	if !slices.Equal(gotScript, wantScript) {
		t.Fatalf("Script = %q, want %q", gotScript, wantScript)
	}

	// Extract & VerifyReplay on completed multi-step proof.
	cand, err := sess.Extract(ctx, step4.State.ID)
	if err != nil {
		t.Fatalf("Extract: %v", err)
	}
	if _, err := cand.Statement.ID(cand.Parameters); err != nil {
		t.Fatalf("extracted statement ID: %v", err)
	}
	if _, err := cand.Proof.ID(cand.Parameters); err != nil {
		t.Fatalf("extracted proof ID: %v", err)
	}

	ev, err := sess.VerifyReplay(ctx, step4.State.ID, axioms.CoreAxiomPolicy())
	if err != nil {
		t.Fatalf("VerifyReplay: %v", err)
	}
	if !ev.Verified || !ev.FreshProcessOK || ev.KernelStatus != "proved" ||
		ev.StatementID == "" || ev.BodyID == "" || len(ev.PolicyViolations) != 0 ||
		slices.Contains(ev.Axioms, "sorryAx") || ev.Script == "" {
		t.Fatalf("unexpected ReplayEvidence: %+v", ev)
	}

	t.Run("replay setup error", func(t *testing.T) {
		t.Setenv("TMPDIR", filepath.Join(t.TempDir(), "missing"))
		ev, err := sess.VerifyReplay(ctx, step4.State.ID, axioms.CoreAxiomPolicy())
		if !errors.Is(err, os.ErrNotExist) || ev.Verified {
			t.Fatalf("VerifyReplay with missing temp directory: verified=%t err=%v", ev.Verified, err)
		}
	})

	// Independent VerifyScript from scratch.
	ev2, err := proofstate.VerifyScript(ctx, root, proofstate.OpenOptions{
		Modules:   []string{"Demo"},
		UseCache:  true,
		Toolchain: &tc,
	}, "", stmt, wantScript, axioms.CoreAxiomPolicy())
	if err != nil {
		t.Fatalf("VerifyScript: %v", err)
	}
	if !ev2.Verified || !ev2.FreshProcessOK || ev2.KernelStatus != "proved" || ev2.StatementID != ev.StatementID {
		t.Fatalf("VerifyScript mismatch: got=%+v want StatementID=%s", ev2, ev.StatementID)
	}
}

func TestStartTheoremWithHeader(t *testing.T) {
	ctx := t.Context()
	root, tc := buildFixtureProject(t, "v4.37.1")

	sess, err := proofstate.Open(ctx, root, proofstate.OpenOptions{
		Modules:   []string{"Demo"},
		UseCache:  true,
		Toolchain: &tc,
	})
	if err != nil {
		t.Fatalf("Open: %v", err)
	}
	defer sess.Close()

	header := "open Helper\ntheorem localHelper (a : Nat) : a + 0 = a := Nat.add_zero a\n"
	st, err := sess.StartTheorem(ctx, header, "∀ (a b : Nat), a + b = b + a ∧ a + 0 = a")
	if err != nil {
		t.Fatalf("StartTheorem: %v", err)
	}
	step, err := sess.Try(ctx, st.ID, "intro a b; exact ⟨helperComm a b, localHelper a⟩", proofstate.Budget{})
	if err != nil || !step.OK || step.State == nil || !step.State.Complete {
		t.Fatalf("Try with open Helper + localHelper: err=%v res=%+v", err, step)
	}
	ev, err := sess.VerifyReplay(ctx, step.State.ID, axioms.CoreAxiomPolicy())
	if err != nil {
		t.Fatalf("VerifyReplay: %v", err)
	}
	if !ev.Verified || !ev.FreshProcessOK || ev.KernelStatus != "proved" {
		t.Fatalf("unexpected VerifyReplay: %+v", ev)
	}
}

func TestNegativeControls(t *testing.T) {
	ctx := t.Context()
	root, tc := buildFixtureProject(t, "v4.37.1")

	sess, err := proofstate.Open(ctx, root, proofstate.OpenOptions{
		Modules:   []string{"Demo"},
		UseCache:  true,
		Toolchain: &tc,
		Budget:    proofstate.Budget{MaxDepth: 4, MaxStates: 32},
	})
	if err != nil {
		t.Fatalf("Open: %v", err)
	}
	defer sess.Close()

	t.Run("IncompleteAndSorryRejected", func(t *testing.T) {
		st, err := sess.StartGoal(ctx, "∀ (n : Nat), n + 0 = n")
		if err != nil {
			t.Fatalf("StartGoal: %v", err)
		}
		if _, err := sess.Extract(ctx, st.ID); !errors.Is(err, proofstate.ErrNotComplete) {
			t.Fatalf("Extract(incomplete) = %v, want ErrNotComplete", err)
		}
		if _, err := sess.VerifyReplay(ctx, st.ID, axioms.CoreAxiomPolicy()); !errors.Is(err, proofstate.ErrNotComplete) {
			t.Fatalf("VerifyReplay(incomplete) = %v, want ErrNotComplete", err)
		}

		sr, err := sess.Try(ctx, st.ID, "sorry", proofstate.Budget{})
		if err != nil || !sr.OK || sr.State == nil || !sr.State.HasSorry {
			t.Fatalf("Try(sorry): err=%v res=%+v", err, sr)
		}
		if _, err := sess.Extract(ctx, sr.State.ID); !errors.Is(err, proofstate.ErrHasSorry) {
			t.Fatalf("Extract(sorry) = %v, want ErrHasSorry", err)
		}
		if _, err := sess.VerifyReplay(ctx, sr.State.ID, axioms.CoreAxiomPolicy()); !errors.Is(err, proofstate.ErrHasSorry) {
			t.Fatalf("VerifyReplay(sorry) = %v, want ErrHasSorry", err)
		}

		// Transitive sorry via imported sorryLemma is caught by independent synthesis.Checker!
		stFalse, err := sess.StartGoal(ctx, "False")
		if err != nil {
			t.Fatalf("StartGoal(False): %v", err)
		}
		tr, err := sess.Try(ctx, stFalse.ID, "exact sorryLemma", proofstate.Budget{})
		if err != nil || !tr.OK || tr.State == nil || !tr.State.Complete {
			t.Fatalf("Try(exact sorryLemma): err=%v res=%+v", err, tr)
		}
		ev, err := sess.VerifyReplay(ctx, tr.State.ID, axioms.CoreAxiomPolicy())
		if !errors.Is(err, proofstate.ErrHasSorry) || ev.Verified || ev.KernelStatus != "sorry" {
			t.Fatalf("VerifyReplay(transitive sorry) = (%+v, %v), want ErrHasSorry + status=sorry", ev, err)
		}
	})

	t.Run("CustomAxiomPolicyEnforced", func(t *testing.T) {
		st, err := sess.StartGoal(ctx, "True")
		if err != nil {
			t.Fatalf("StartGoal(True): %v", err)
		}
		res, err := sess.Try(ctx, st.ID, "exact demoFact", proofstate.Budget{})
		if err != nil || !res.OK || res.State == nil || !res.State.Complete {
			t.Fatalf("Try(exact demoFact): err=%v res=%+v", err, res)
		}
		evCore, err := sess.VerifyReplay(ctx, res.State.ID, axioms.CoreAxiomPolicy())
		if err != nil {
			t.Fatalf("VerifyReplay(core policy): %v", err)
		}
		if evCore.Verified || evCore.KernelStatus != "proved" || !slices.Contains(evCore.PolicyViolations, "customFact") {
			t.Fatalf("expected customFact violation, got %+v", evCore)
		}
		evAllowed, err := sess.VerifyReplay(ctx, res.State.ID, axioms.AxiomPolicy{
			AllowCore:   true,
			AllowCustom: []string{"customFact"},
		})
		if err != nil {
			t.Fatalf("VerifyReplay(custom allowed): %v", err)
		}
		if !evAllowed.Verified || len(evAllowed.PolicyViolations) != 0 {
			t.Fatalf("expected customFact allowed, got %+v", evAllowed)
		}
	})

	t.Run("HeartbeatTimeoutRecoversCleanly", func(t *testing.T) {
		st, err := sess.StartGoal(ctx, "∀ (a b c : Nat), a + b + c = c + b + a")
		if err != nil {
			t.Fatalf("StartGoal: %v", err)
		}
		// Tiny heartbeat budget must trip maxHeartbeats without crashing the worker.
		timeoutRes, err := sess.Try(ctx, st.ID, "intro a b c; omega", proofstate.Budget{MaxHeartbeats: 50})
		if err != nil {
			t.Fatalf("Try(tiny heartbeats) returned transport error: %v", err)
		}
		if timeoutRes.OK || !timeoutRes.BudgetExceeded {
			t.Fatalf("expected BudgetExceeded on tiny heartbeat budget, got %+v", timeoutRes)
		}
		// Worker must still be alive and parent state intact!
		okRes, err := sess.Try(ctx, st.ID, "intro a b c; omega", proofstate.Budget{})
		if err != nil || !okRes.OK || okRes.State == nil || !okRes.State.Complete {
			t.Fatalf("recovery after heartbeat timeout failed: err=%v res=%+v", err, okRes)
		}
	})

	t.Run("DepthLimitEnforced", func(t *testing.T) {
		st, err := sess.StartGoal(ctx, "True")
		if err != nil {
			t.Fatalf("StartGoal: %v", err)
		}
		cur := st.ID
		for i := 0; i < 4; i++ {
			step, err := sess.Try(ctx, cur, "skip", proofstate.Budget{})
			if err != nil || !step.OK || step.State == nil {
				t.Fatalf("step %d: err=%v res=%+v", i, err, step)
			}
			cur = step.State.ID
		}
		if _, err := sess.Try(ctx, cur, "skip", proofstate.Budget{}); !errors.Is(err, proofstate.ErrBudgetExceeded) {
			t.Fatalf("exceeding MaxDepth = %v, want ErrBudgetExceeded", err)
		}
	})

	t.Run("RestartInvalidatesOldHandles", func(t *testing.T) {
		st, err := sess.StartGoal(ctx, "True")
		if err != nil {
			t.Fatalf("StartGoal: %v", err)
		}
		if err := sess.Restart(ctx); err != nil {
			t.Fatalf("Restart: %v", err)
		}
		if _, err := sess.Goals(ctx, st.ID); !errors.Is(err, proofstate.ErrStaleState) {
			t.Fatalf("Goals after Restart = %v, want ErrStaleState", err)
		}
		fresh, err := sess.StartGoal(ctx, "True")
		if err != nil {
			t.Fatalf("StartGoal after Restart: %v", err)
		}
		res, err := sess.Try(ctx, fresh.ID, "trivial", proofstate.Budget{})
		if err != nil || !res.OK || res.State == nil || !res.State.Complete {
			t.Fatalf("Try after Restart: err=%v res=%+v", err, res)
		}
	})

	t.Run("CancellationKillsWorkerCleanly", func(t *testing.T) {
		st, err := sess.StartGoal(ctx, "slowTree 20 0 = 0")
		if err != nil {
			t.Fatalf("StartGoal: %v", err)
		}
		cancelCtx, cancel := context.WithTimeout(ctx, 25*time.Millisecond)
		defer cancel()
		_, err = sess.Try(cancelCtx, st.ID, "rfl", proofstate.Budget{MaxHeartbeats: 500_000_000})
		if !errors.Is(err, context.DeadlineExceeded) {
			t.Fatalf("expected context.DeadlineExceeded on cancelled rfl, got %v", err)
		}
		// Old handle must be stale because the worker was killed cleanly.
		if _, err := sess.Goals(ctx, st.ID); !errors.Is(err, proofstate.ErrStaleState) {
			t.Fatalf("Goals after cancel = %v, want ErrStaleState", err)
		}
		// Restart restores a clean worker with zero leaked responses.
		if err := sess.Restart(ctx); err != nil {
			t.Fatalf("Restart after cancel: %v", err)
		}
		fresh, err := sess.StartGoal(ctx, "2 + 2 = 4")
		if err != nil {
			t.Fatalf("StartGoal after cancel+Restart: %v", err)
		}
		res, err := sess.Try(ctx, fresh.ID, "rfl", proofstate.Budget{})
		if err != nil || !res.OK || res.State == nil || !res.State.Complete {
			t.Fatalf("Try after cancel+Restart: err=%v res=%+v", err, res)
		}
	})

	t.Run("InputsChangedInvalidatesHandles", func(t *testing.T) {
		st, err := sess.StartGoal(ctx, "True")
		if err != nil {
			t.Fatalf("StartGoal: %v", err)
		}
		oldSources := sess.Binding().SourcesSHA256
		demoPath := filepath.Join(root, "Demo.lean")
		orig, err := os.ReadFile(demoPath)
		if err != nil {
			t.Fatalf("read Demo.lean: %v", err)
		}
		if err := os.WriteFile(demoPath, append(orig, []byte("\ndef edited : Nat := 42\n")...), 0600); err != nil {
			t.Fatalf("edit Demo.lean: %v", err)
		}
		if err := sess.CheckFreshness(ctx); !errors.Is(err, proofstate.ErrInputsChanged) {
			t.Fatalf("CheckFreshness after edit = %v, want ErrInputsChanged", err)
		}
		if _, err := sess.Try(ctx, st.ID, "trivial", proofstate.Budget{}); !errors.Is(err, proofstate.ErrInputsChanged) {
			t.Fatalf("Try after edit = %v, want ErrInputsChanged", err)
		}
		// Rebuild and Restart -> fresh binding with new source hash.
		if res, err := lake.Build(ctx, tc, root, lake.BuildOptions{}, "Demo"); err != nil {
			t.Fatalf("rebuild Demo: %v %+v", err, res)
		}
		if err := sess.Restart(ctx); err != nil {
			t.Fatalf("Restart after rebuild: %v", err)
		}
		if sess.Binding().SourcesSHA256 == oldSources {
			t.Fatal("expected SourcesSHA256 to change after rebuild + Restart")
		}
		if _, err := sess.Goals(ctx, st.ID); !errors.Is(err, proofstate.ErrStaleState) {
			t.Fatalf("old handle after rebuild+Restart = %v, want ErrStaleState", err)
		}
	})

	t.Run("CloseIsIdempotent", func(t *testing.T) {
		if err := sess.Close(); err != nil {
			t.Fatalf("first Close: %v", err)
		}
		if err := sess.Close(); err != nil {
			t.Fatalf("second Close: %v", err)
		}
		if _, err := sess.StartGoal(ctx, "True"); !errors.Is(err, proofstate.ErrSessionClosed) {
			t.Fatalf("StartGoal after Close = %v, want ErrSessionClosed", err)
		}
	})
}

func TestCrossVersionMatrix(t *testing.T) {
	releases := []string{"v4.29.1", "v4.34.0", "v4.36.0", "v4.37.1"}
	for _, rel := range releases {
		t.Run(rel, func(t *testing.T) {
			ctx := t.Context()
			root, tc := buildFixtureProject(t, rel)
			start := time.Now()

			sess, err := proofstate.Open(ctx, root, proofstate.OpenOptions{
				Modules:   []string{"Demo"},
				UseCache:  true,
				Toolchain: &tc,
			})
			if err != nil {
				t.Fatalf("Open(%s): %v", rel, err)
			}
			defer sess.Close()

			const stmt = "∀ (a b : Nat), a + b = b + a ∧ a + 0 = a"
			st, err := sess.StartGoal(ctx, stmt)
			if err != nil {
				t.Fatalf("StartGoal(%s): %v", rel, err)
			}

			tactics := []string{
				"skip",
				"intro a b",
				"exact Nat.zero",
				"sorry",
				"intro a b; exact ⟨Nat.add_comm a b, Nat.add_zero a⟩",
			}
			rs, err := sess.TryMany(ctx, st.ID, tactics, proofstate.Budget{})
			if err != nil {
				t.Fatalf("TryMany(%s): %v", rel, err)
			}
			if !rs[0].OK || rs[0].Progress {
				t.Fatalf("%s skip mismatch: %+v", rel, rs[0])
			}
			if !rs[1].OK || !rs[1].Progress || rs[1].State.Complete {
				t.Fatalf("%s intro mismatch: %+v", rel, rs[1])
			}
			if rs[2].OK || rs[2].Error == "" {
				t.Fatalf("%s failing tactic mismatch: %+v", rel, rs[2])
			}
			if !rs[3].OK || !rs[3].State.HasSorry {
				t.Fatalf("%s sorry mismatch: %+v", rel, rs[3])
			}
			if !rs[4].OK || !rs[4].State.Complete || rs[4].State.HasSorry {
				t.Fatalf("%s closing mismatch: %+v", rel, rs[4])
			}

			// Verify sibling isolation on root state.
			rootNow, err := sess.Goals(ctx, st.ID)
			if err != nil || rootNow.Complete || len(rootNow.Goals) != 1 {
				t.Fatalf("%s root isolation failed: err=%v st=%+v", rel, err, rootNow)
			}

			// Verify heartbeat timeout recovery on every release.
			hbRes, err := sess.Try(ctx, st.ID, "intro a b; omega", proofstate.Budget{MaxHeartbeats: 50})
			if err != nil || hbRes.OK || !hbRes.BudgetExceeded {
				t.Fatalf("%s heartbeat budget failed: err=%v res=%+v", rel, err, hbRes)
			}

			cand, err := sess.Extract(ctx, rs[4].State.ID)
			if err != nil {
				t.Fatalf("Extract(%s): %v", rel, err)
			}
			ev, err := sess.VerifyReplay(ctx, rs[4].State.ID, axioms.CoreAxiomPolicy())
			if err != nil {
				t.Fatalf("VerifyReplay(%s): %v", rel, err)
			}
			if !ev.Verified || !ev.FreshProcessOK || ev.KernelStatus != "proved" || len(ev.PolicyViolations) != 0 {
				t.Fatalf("%s VerifyReplay failed: %+v", rel, ev)
			}
			stmtID, _ := cand.Statement.ID(cand.Parameters)
			bodyID, _ := cand.Proof.ID(cand.Parameters)
			t.Logf("%s PASS rev=%s stmtID=%s bodyID=%s axioms=%v elapsed=%s",
				rel, tc.Profile.Revision[:12], stmtID[:16], bodyID[:16], ev.Axioms, time.Since(start).Round(time.Millisecond))
		})
	}
}

func TestVerifyScript_RejectsBadScript(t *testing.T) {
	ctx := t.Context()
	root, tc := buildFixtureProject(t, "v4.37.1")
	_, err := proofstate.VerifyScript(ctx, root, proofstate.OpenOptions{
		Modules:   []string{"Demo"},
		Toolchain: &tc,
	}, "", "∀ (a b : Nat), a + b = b + a", []string{"exact Nat.zero"}, axioms.CoreAxiomPolicy())
	if err == nil || !strings.Contains(err.Error(), "failed") {
		t.Fatalf("VerifyScript(bad) = %v, want failure error", err)
	}
}
