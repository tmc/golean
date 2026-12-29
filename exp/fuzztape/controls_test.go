package fuzztape_test

import (
	"context"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"slices"
	"testing"
	"time"

	ft "github.com/tmc/fuzztape"
	"github.com/tmc/golean/exp/challenge"
	expft "github.com/tmc/golean/exp/fuzztape"
	"github.com/tmc/golean/exp/internal/axioms"
	"github.com/tmc/golean/exp/proofstate"
)

// ControlMatrixReport aggregates paired control outcomes with separate
// accounting for undetected mutations, false alarms, inconclusive runs, and
// replay failures.
type ControlMatrixReport struct {
	Schema              string                          `json:"schema"`
	Controls            []challenge.PairedControlResult `json:"controls"`
	InconclusiveChecks  []challenge.Result              `json:"inconclusive_checks"`
	UndetectedMutations int                             `json:"undetected_mutations"`
	FalseAlarms         int                             `json:"false_alarms"`
	InconclusiveRuns    int                             `json:"inconclusive_runs"`
	ReplayFailures      int                             `json:"replay_failures"`
	TraceArtifacts      []expft.TraceArtifact           `json:"trace_artifacts"`
}

func TestPairedControlsSuite(t *testing.T) {
	ctx := t.Context()
	policy := axioms.CoreAxiomPolicy()
	corpusDir := filepath.Join(t.TempDir(), "controls_corpus")

	report := ControlMatrixReport{
		Schema: "golean.fuzztape.controls/v1",
	}

	recordPair := func(name string, expected challenge.FailureClass, clean, mut challenge.Result, replayOK bool, notes string) {
		t.Helper()
		if err := clean.Validate(); err != nil {
			t.Fatalf("%s clean result invalid: %v", name, err)
		}
		if err := mut.Validate(); err != nil {
			t.Fatalf("%s mutation result invalid: %v", name, err)
		}
		clean.ObligationID = name + "/clean"
		clean.IsMutation = false
		mut.ObligationID = name + "/mutation"
		mut.IsMutation = true
		mut.ExpectedFailure = expected
		mut.Detected = mut.Status == challenge.StatusRefuted && mut.FailureClass == expected

		if clean.Status != challenge.StatusPassed {
			report.FalseAlarms++
		}
		if !mut.Detected {
			report.UndetectedMutations++
		}
		if !replayOK {
			report.ReplayFailures++
		}
		report.Controls = append(report.Controls, challenge.PairedControlResult{
			ControlName: name,
			Clean:       clean,
			Mutation:    mut,
			Passed:      clean.Status == challenge.StatusPassed && mut.Detected && replayOK,
			Notes:       notes,
		})
	}

	// 1. Missing premise vs clean control (fuzztape typed search + shrink + independent replay).
	mpMut, err := expft.RefuteLeftCancel("controls/missing_premise", 5001, 4, 512, false, corpusDir)
	if err != nil {
		t.Fatalf("RefuteLeftCancel(mut): %v", err)
	}
	mpCleanOut, err := expft.RefuteLeftCancel("controls/missing_premise_clean", 5001, 4, 512, true, "")
	if err != nil {
		t.Fatalf("RefuteLeftCancel(clean): %v", err)
	}
	mpClean := challenge.Result{
		Name:       "left_cancel_surjective_g",
		Status:     challenge.StatusPassed,
		NonVacuity: mpCleanOut.NonVacuity,
	}
	if mpCleanOut.Found || mpCleanOut.NonVacuity == nil || !mpCleanOut.NonVacuity.Accepted {
		mpClean.Status = challenge.StatusRefuted
		mpClean.FailureClass = challenge.FailureVacuousGuard
	}
	mpReplayOK := mpMut.Found && mpMut.ReplayResult.Status == challenge.StatusRefuted &&
		mpMut.ReplayResult.FailureClass == challenge.FailureMissingPremise &&
		mpMut.ReplayResult.Witness != nil && mpMut.ReplayResult.Witness.PremisesHeld && !mpMut.ReplayResult.Witness.ConclusionHeld
	recordPair("missing_premise", challenge.FailureMissingPremise, mpClean, mpMut.ReducedResult, mpReplayOK,
		"typed fuzztape left-cancellation countermodel shrunk & replayed vs clean Surjective(g) control")
	report.TraceArtifacts = append(report.TraceArtifacts, mpMut.Trace)

	// 2. Vacuous guard vs clean non-vacuous guarded control.
	genPair := expft.GenBitVecPair()
	pairTape := ft.New([]byte{0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 0x80, 0xff})
	pairs := make([][2]uint32, 32)
	for i := range pairs {
		pairs[i] = genPair(pairTape)
	}
	midpointNaive := func(a, b uint32) uint32 { return (a + b) / 2 }
	midpointExact := func(a, b uint32) uint32 { return uint32((uint64(a) + uint64(b)) / 2) }
	vacClean := challenge.CheckGuardedBitVecLaw(func(a, b uint32) bool { return a+b >= a }, midpointNaive, midpointExact, pairs)
	vacMut := challenge.CheckGuardedBitVecLaw(func(a, b uint32) bool { return a < b && b < a }, midpointNaive, midpointExact, pairs)
	vacReplay := challenge.CheckGuardedBitVecLaw(func(a, b uint32) bool { return a < b && b < a }, midpointNaive, midpointExact, pairs)
	recordPair("vacuous_guard", challenge.FailureVacuousGuard, vacClean, vacMut,
		vacReplay.Status == challenge.StatusRefuted && vacReplay.FailureClass == challenge.FailureVacuousGuard,
		"non-vacuous uint32 midpoint guard vs unsatisfiable guard")

	// 3. Wrong operator mapping vs clean control (typed fuzztape search + shrink + replay).
	refAnd := func(a, b uint32) (uint32, error) { return a & b, nil }
	candAnd := func(a, b uint32) (uint32, error) { return a & b, nil }
	candOr := func(a, b uint32) (uint32, error) { return a | b, nil }
	mapMutOut, err := expft.RefuteTyped(
		"controls/wrong_mapping", 5003, 512, 32, corpusDir,
		expft.GenBitVecPair(),
		func(pair [2]uint32) challenge.Result {
			return challenge.CheckMapping(refAnd, candOr, [][2]uint32{pair}, ctx)
		},
		func(r challenge.Result) bool {
			return r.Status == challenge.StatusRefuted && r.FailureClass == challenge.FailureWrongMapping
		},
	)
	if err != nil {
		t.Fatalf("RefuteTyped(wrong_mapping): %v", err)
	}
	mapClean := challenge.CheckMapping(refAnd, candAnd, pairs, ctx)
	mapReplayOK := mapMutOut.Found && mapMutOut.ReplayResult.Status == challenge.StatusRefuted &&
		mapMutOut.ReplayResult.FailureClass == challenge.FailureWrongMapping
	recordPair("wrong_mapping", challenge.FailureWrongMapping, mapClean, mapMutOut.ReducedResult, mapReplayOK,
		"exact bitwise AND mapping vs swapped bitwise OR shrunk & replayed via fuzztape")
	report.TraceArtifacts = append(report.TraceArtifacts, mapMutOut.Trace)

	// Timeouts and evaluator errors must be inconclusive.
	checkInconclusive := func(name string, wantClass challenge.FailureClass, r challenge.Result) {
		t.Helper()
		if err := r.Validate(); err != nil {
			t.Fatalf("%s invalid result: %v", name, err)
		}
		if r.Status != challenge.StatusInconclusive || r.FailureClass != wantClass {
			t.Fatalf("%s soundness violation: got status=%q class=%q, want inconclusive/%q", name, r.Status, r.FailureClass, wantClass)
		}
		report.InconclusiveRuns++
		report.InconclusiveChecks = append(report.InconclusiveChecks, r)
	}

	// Expired deadline timeout check.
	timeoutRes := challenge.VerifyTimeoutInconclusive(ctx)
	checkInconclusive("expired_deadline_timeout", challenge.FailureTimeout, timeoutRes)

	// Evaluator error check.
	evalErrRes := challenge.CheckMapping(
		func(a, b uint32) (uint32, error) { return a & b, nil },
		func(a, b uint32) (uint32, error) { return 0, errors.New("evaluator transport fault") },
		[][2]uint32{{1, 2}},
		ctx,
	)
	checkInconclusive("evaluator_error", challenge.FailureEvalError, evalErrRes)

	if os.Getenv("GOLEAN_TEST_RELEASE") != "v4.37.1" {
		if len(report.Controls) != 3 || report.FalseAlarms != 0 || report.UndetectedMutations != 0 || report.ReplayFailures != 0 {
			t.Fatalf("model controls: %+v", report)
		}
		t.Log("set GOLEAN_TEST_RELEASE=v4.37.1 for live controls")
		return
	}

	// 4 & 5. Live Lean 4.37.1 controls: stale worker result vs fresh control, and sorry proof vs real kernel-verified proof.
	fixtureDir := t.TempDir()
	tc, err := expft.BuildLeanFixture(ctx, fixtureDir, "v4.37.1")
	if err != nil {
		t.Fatalf("Lean v4.37.1 fixture unavailable for live controls: %v", err)
	}

	sess, err := proofstate.Open(ctx, fixtureDir, proofstate.OpenOptions{
		Modules:   []string{"Demo"},
		UseCache:  true,
		Toolchain: &tc,
	})
	if err != nil {
		t.Fatalf("proofstate.Open: %v", err)
	}
	defer sess.Close()
	binding := sess.Binding()

	// 5. Sorry proof (direct + transitive sorryLemma) vs real kernel-verified proof (live Lean 4.37.1).
	const proofStmt = "∀ (a b : Nat), a + b = b + a ∧ a + 0 = a"
	stClean, err := sess.StartGoal(ctx, proofStmt)
	if err != nil {
		t.Fatalf("StartGoal(clean): %v", err)
	}
	realStep, err := sess.Try(ctx, stClean.ID, "intro a b; omega", proofstate.Budget{})
	if err != nil || !realStep.OK || realStep.State == nil || !realStep.State.Complete {
		t.Fatalf("Try(real proof): err=%v res=%+v", err, realStep)
	}
	realEv, err := sess.VerifyReplay(ctx, realStep.State.ID, policy)
	if err != nil || !realEv.Verified || !realEv.FreshProcessOK {
		t.Fatalf("VerifyReplay(real proof): err=%v ev=%+v", err, realEv)
	}
	sorryCleanRes := challenge.CheckKernelPolicy(realEv.KernelStatus, realEv.Axioms, false, false, policy)

	// Direct sorry proof -> ErrHasSorry.
	sorryStep, err := sess.Try(ctx, stClean.ID, "sorry", proofstate.Budget{})
	if err != nil || !sorryStep.OK || sorryStep.State == nil || !sorryStep.State.HasSorry {
		t.Fatalf("Try(sorry): err=%v res=%+v", err, sorryStep)
	}
	_, sorryErr := sess.VerifyReplay(ctx, sorryStep.State.ID, policy)
	if !errors.Is(sorryErr, proofstate.ErrHasSorry) {
		t.Fatalf("VerifyReplay(direct sorry) = %v, want ErrHasSorry", sorryErr)
	}
	// Transitive sorry via imported sorryLemma -> ErrHasSorry + KernelStatus=="sorry".
	stFalse, err := sess.StartGoal(ctx, "False")
	if err != nil {
		t.Fatalf("StartGoal(False): %v", err)
	}
	transStep, err := sess.Try(ctx, stFalse.ID, "exact sorryLemma", proofstate.Budget{})
	if err != nil || !transStep.OK || transStep.State == nil || !transStep.State.Complete {
		t.Fatalf("Try(exact sorryLemma): err=%v res=%+v", err, transStep)
	}
	transEv, transErr := sess.VerifyReplay(ctx, transStep.State.ID, policy)
	if !errors.Is(transErr, proofstate.ErrHasSorry) || transEv.Verified || transEv.KernelStatus != "sorry" {
		t.Fatalf("VerifyReplay(transitive sorry) = (%+v, %v), want ErrHasSorry + status=sorry", transEv, transErr)
	}
	sorryMutRes := challenge.CheckKernelPolicy(transEv.KernelStatus, transEv.Axioms, errors.Is(transErr, proofstate.ErrHasSorry), false, policy)
	// Independent fresh VerifyScript replay of the clean proof.
	freshScriptEv, err := proofstate.VerifyScript(ctx, fixtureDir, proofstate.OpenOptions{
		Modules:   []string{"Demo"},
		UseCache:  true,
		Toolchain: &tc,
	}, "", proofStmt, []string{"intro a b; omega"}, policy)
	sorryReplayOK := err == nil && freshScriptEv.Verified && freshScriptEv.StatementID == realEv.StatementID
	recordPair("sorry_live_lean", challenge.FailureSorry, sorryCleanRes, sorryMutRes, sorryReplayOK,
		"live Lean 4.37.1 kernel-verified proof vs direct & transitive sorry proof")

	// Live Lean 4.37.1 timeout/cancellation mapped to StatusInconclusive.
	// Run before editing Demo.lean so the session stays fresh and needs no rebuild.
	slowSt, err := sess.StartGoal(ctx, "slowTree 20 0 = 0")
	if err != nil {
		t.Fatalf("StartGoal(slowTree): %v", err)
	}
	cancelCtx, cancel := context.WithTimeout(ctx, 25*time.Millisecond)
	defer cancel()
	_, liveTimeoutErr := sess.Try(cancelCtx, slowSt.ID, "rfl", proofstate.Budget{MaxHeartbeats: 500_000_000})
	if !errors.Is(liveTimeoutErr, context.DeadlineExceeded) {
		t.Fatalf("expected live Lean timeout DeadlineExceeded, got %v", liveTimeoutErr)
	}
	if err := sess.Restart(ctx); err != nil {
		t.Fatalf("Restart after live timeout probe: %v", err)
	}

	// 4. Stale worker result vs fresh control (live Lean 4.37.1).
	stBeforeEdit, err := sess.StartGoal(ctx, proofStmt)
	if err != nil {
		t.Fatalf("StartGoal(before edit): %v", err)
	}
	stepBeforeEdit, err := sess.Try(ctx, stBeforeEdit.ID, "intro a b; omega", proofstate.Budget{})
	if err != nil || !stepBeforeEdit.OK || stepBeforeEdit.State == nil || !stepBeforeEdit.State.Complete {
		t.Fatalf("Try(before edit): err=%v res=%+v", err, stepBeforeEdit)
	}
	freshControlRes := challenge.CheckKernelPolicy(realEv.KernelStatus, realEv.Axioms, false, false, policy)
	demoPath := filepath.Join(fixtureDir, "Demo.lean")
	origDemo, err := os.ReadFile(demoPath)
	if err != nil {
		t.Fatalf("read Demo.lean: %v", err)
	}
	if err := os.WriteFile(demoPath, append(origDemo, []byte("\ndef staleCheck : Nat := 7\n")...), 0600); err != nil {
		t.Fatalf("edit Demo.lean: %v", err)
	}
	_, staleErr := sess.VerifyReplay(ctx, stepBeforeEdit.State.ID, policy)
	isStale := errors.Is(staleErr, proofstate.ErrInputsChanged) || errors.Is(staleErr, proofstate.ErrStaleState)
	staleMutRes := challenge.CheckKernelPolicy("proved", realEv.Axioms, false, isStale, policy)
	staleReplayOK := isStale && staleMutRes.Status == challenge.StatusRefuted && staleMutRes.FailureClass == challenge.FailureStaleResult
	recordPair("stale_result_live_lean", challenge.FailureStaleResult, freshControlRes, staleMutRes, staleReplayOK,
		"live Lean 4.37.1 fresh VerifyReplay vs post-edit stale worker handle (ErrInputsChanged)")

	// Record the live Lean 4.37.1 timeout/cancellation as StatusInconclusive.
	liveTimeoutRes := challenge.CheckKernelPolicy("timeout", nil, false, false, policy)
	liveTimeoutRes.Name = "live_lean_timeout"
	liveTimeoutRes.Diagnostics = liveTimeoutErr.Error()
	checkInconclusive("live_lean_timeout", challenge.FailureTimeout, liveTimeoutRes)

	// Attach a live-bound TraceArtifact linking original + reduced tapes and verify JSON serialization.
	liveTrace := expft.BuildTraceArtifact("controls-matrix-missing-premise", proofStmt, &binding, mpMut.TapeLink, &mpMut.ReducedResult)
	tracePath := filepath.Join(t.TempDir(), "controls_trace_artifact.json")
	if err := expft.WriteTraceArtifact(tracePath, liveTrace); err != nil {
		t.Fatalf("WriteTraceArtifact: %v", err)
	}
	rtTrace, err := expft.ReadTraceArtifact(tracePath)
	if err != nil {
		t.Fatalf("ReadTraceArtifact: %v", err)
	}
	if rtTrace.Schema != expft.ProofTraceSchema || rtTrace.Binding == nil || rtTrace.Binding.Toolchain.Release != "v4.37.1" ||
		rtTrace.Tape == nil || rtTrace.Tape.OriginalSHA256 == "" || rtTrace.Tape.ReducedSHA256 == "" ||
		rtTrace.FuzztapeRef == nil || rtTrace.FuzztapeRef.ReplayToken != mpMut.ReplayToken {
		t.Fatalf("controls TraceArtifact round-trip mismatch: %+v", rtTrace)
	}

	// Verify ControlMatrixReport JSON serialization and strict matrix assertions.
	reportJSON, err := json.MarshalIndent(report, "", "  ")
	if err != nil {
		t.Fatalf("marshal ControlMatrixReport: %v", err)
	}
	reportPath := filepath.Join(t.TempDir(), "control_matrix_report.json")
	if err := os.WriteFile(reportPath, reportJSON, 0600); err != nil {
		t.Fatalf("write report: %v", err)
	}

	if report.UndetectedMutations != 0 {
		t.Fatalf("undetected mutations = %d, want 0", report.UndetectedMutations)
	}
	if report.FalseAlarms != 0 {
		t.Fatalf("false alarms = %d, want 0", report.FalseAlarms)
	}
	if report.ReplayFailures != 0 {
		t.Fatalf("replay failures = %d, want 0", report.ReplayFailures)
	}
	if report.InconclusiveRuns != 3 {
		t.Fatalf("inconclusive runs = %d, want 3", report.InconclusiveRuns)
	}
	for _, c := range report.Controls {
		if !c.Passed {
			t.Fatalf("paired control %q failed: clean=%+v mut=%+v", c.ControlName, c.Clean, c.Mutation)
		}
	}

	// Verify all required control names are present.
	gotNames := make([]string, len(report.Controls))
	for i, c := range report.Controls {
		gotNames[i] = c.ControlName
	}
	for _, want := range []string{"missing_premise", "vacuous_guard", "wrong_mapping", "sorry_live_lean", "stale_result_live_lean"} {
		if !slices.Contains(gotNames, want) {
			t.Fatalf("missing required control %q in %v", want, gotNames)
		}
	}

	t.Logf("paired-control matrix complete: controls=%d undetected_mutations=%d false_alarms=%d inconclusive_runs=%d replay_failures=%d trace_artifacts=%d",
		len(report.Controls), report.UndetectedMutations, report.FalseAlarms, report.InconclusiveRuns, report.ReplayFailures, len(report.TraceArtifacts))
	for _, c := range report.Controls {
		t.Logf("  control %-22s clean=%-6s mutation=%-7s class=%-18s passed=%t",
			c.ControlName, c.Clean.Status, c.Mutation.Status, c.Mutation.FailureClass, c.Passed)
	}
	for _, inc := range report.InconclusiveChecks {
		t.Logf("  inconclusive %-17s status=%-12s class=%s", inc.Name, inc.Status, inc.FailureClass)
	}
}
