package proofbench_test

import (
	"bytes"
	"context"
	"errors"
	"os"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/tmc/golean/exp/challenge"
	"github.com/tmc/golean/exp/proofbench"
	"github.com/tmc/golean/toolchain"
)

func TestDefaultSuiteValidateAndHonestCoverage(t *testing.T) {
	suite := proofbench.DefaultSuite()
	if err := suite.Validate(); err != nil {
		t.Fatalf("DefaultSuite.Validate: %v", err)
	}

	cov := suite.Coverage()
	if cov.Target != 100 {
		t.Fatalf("Target = %d, want 100", cov.Target)
	}
	if cov.Active+cov.Hold != 100 {
		t.Fatalf("Active(%d) + Hold(%d) != 100", cov.Active, cov.Hold)
	}
	if cov.Active != 22 || cov.Hold != 78 {
		t.Fatalf("got active=%d hold=%d, want active=22 hold=78", cov.Active, cov.Hold)
	}
	if cov.TrainActive != 12 || cov.HeldoutActive != 10 {
		t.Fatalf("got train=%d heldout=%d, want train=12 heldout=10", cov.TrainActive, cov.HeldoutActive)
	}
	if cov.NegativeControlActive != 6 {
		t.Fatalf("got negativeControlActive=%d, want 6", cov.NegativeControlActive)
	}

	if len(suite.Sources) != 1 || suite.Sources[0].Repo != "github.com/tmc/golean" {
		t.Fatalf("unexpected fixture sources: %v", suite.Sources)
	}
	const prefix = "golean@cddedb0d7445082b89fdfbef1015237da0b2e6f1:exp/proofbench/suite.go#"
	pin := suite.Sources[0]
	if "golean@"+pin.Revision+":"+pin.Path+"#" != prefix {
		t.Fatalf("wrong fixture pin: %+v", pin)
	}
	for _, ob := range suite.ActiveObligations() {
		if ob.SourceRef != prefix+ob.ID {
			t.Errorf("%s: unexpected source %q", ob.ID, ob.SourceRef)
		}
	}

	// Verify train and heldout subfamilies are disjoint (specifically width-2 vs width-3 cancellation).
	trainSubs := map[string]bool{}
	heldSubs := map[string]bool{}
	for _, ob := range suite.Obligations {
		if ob.Split == proofbench.SplitTrain {
			trainSubs[ob.Subfamily] = true
		} else {
			heldSubs[ob.Subfamily] = true
		}
	}
	if !trainSubs["cancellation_width2"] || !heldSubs["cancellation_width3"] {
		t.Fatalf("expected cancellation_width2 in train and cancellation_width3 in heldout")
	}
	for sub := range heldSubs {
		if trainSubs[sub] {
			t.Fatalf("subfamily %q leaked between train and heldout", sub)
		}
	}

	// Negative validation checks: ensure Validate rejects every broken invariant.
	t.Run("reject_duplicate_id", func(t *testing.T) {
		bad := proofbench.DefaultSuite()
		bad.Obligations[1].ID = bad.Obligations[0].ID
		if err := bad.Validate(); err == nil || !strings.Contains(err.Error(), "duplicate") {
			t.Fatalf("expected duplicate ID error, got %v", err)
		}
	})
	t.Run("reject_subfamily_leak", func(t *testing.T) {
		bad := proofbench.DefaultSuite()
		for i := range bad.Obligations {
			if bad.Obligations[i].Subfamily == "cancellation_width3" {
				bad.Obligations[i].Subfamily = "cancellation_width2"
				break
			}
		}
		if err := bad.Validate(); err == nil || !strings.Contains(err.Error(), "overlaps train") {
			t.Fatalf("expected train/heldout overlap error, got %v", err)
		}
	})
	t.Run("reject_hold_without_reason", func(t *testing.T) {
		bad := proofbench.DefaultSuite()
		for i := range bad.Obligations {
			if bad.Obligations[i].Status == proofbench.StatusHold {
				bad.Obligations[i].HoldReason = ""
				break
			}
		}
		if err := bad.Validate(); err == nil || !strings.Contains(err.Error(), "empty holdReason") {
			t.Fatalf("expected empty holdReason error, got %v", err)
		}
	})
	t.Run("reject_active_without_statement", func(t *testing.T) {
		bad := proofbench.DefaultSuite()
		bad.Obligations[0].Statement = ""
		if err := bad.Validate(); err == nil || !strings.Contains(err.Error(), "empty statement") {
			t.Fatalf("expected empty statement error, got %v", err)
		}
	})
	t.Run("reject_quota_mismatch", func(t *testing.T) {
		bad := proofbench.DefaultSuite()
		bad.FamilyQuotas[proofbench.FamilySynthesis] = 9
		if err := bad.Validate(); err == nil || !strings.Contains(err.Error(), "quotas sum") {
			t.Fatalf("expected quota sum error, got %v", err)
		}
	})
}

func TestReportSerializationDeterministic(t *testing.T) {
	suite := proofbench.DefaultSuite()
	rep := proofbench.Report{
		Schema:       proofbench.Schema,
		SuiteVersion: suite.Version,
		Toolchain: toolchain.Identity{
			Release:  "v4.37.1",
			Revision: "6be762c4573d",
		},
		Sources:         suite.Sources,
		Budget:          proofbench.DefaultRunBudget(),
		Seed:            42,
		CoverageSummary: suite.Coverage(),
		Arms: []proofbench.ArmReport{
			{
				Arm:                      proofbench.ArmForkSearch,
				ActiveAttempted:          22,
				HoldSkipped:              78,
				TotalTarget:              100,
				TrainSolved:              9,
				HeldoutSolved:            7,
				UniqueFreshlyVerified:    16,
				NegativeControlsDetected: 6,
				NegativeControlsTotal:    6,
				ColdStartupNS:            int64(500 * time.Millisecond),
				WarmP50NS:                int64(2 * time.Millisecond),
				WarmP95NS:                int64(5 * time.Millisecond),
				TotalElapsedNS:           int64(10 * time.Second),
				VerifiedProofsPerHour:    5760.0,
				CoveragePct:              22.0,
				Outcomes: []proofbench.ObligationOutcome{
					{
						ObligationID:   "alg-cancel-w2-01",
						Family:         proofbench.FamilyAlgebraicStructural,
						Subfamily:      "cancellation_width2",
						Split:          proofbench.SplitTrain,
						Status:         proofbench.OutcomeVerified,
						Attempts:       3,
						FreshProcessOK: true,
						KernelVerified: true,
					},
				},
			},
		},
	}

	var buf1, buf2 bytes.Buffer
	if err := proofbench.WriteJSON(&buf1, rep); err != nil {
		t.Fatalf("WriteJSON 1: %v", err)
	}
	if err := proofbench.WriteJSON(&buf2, rep); err != nil {
		t.Fatalf("WriteJSON 2: %v", err)
	}
	if buf1.String() != buf2.String() {
		t.Fatalf("WriteJSON is non-deterministic")
	}

	rt, err := proofbench.ReadJSON(&buf1)
	if err != nil {
		t.Fatalf("ReadJSON: %v", err)
	}
	if rt.Schema != proofbench.Schema || len(rt.Arms) != 1 || rt.Arms[0].UniqueFreshlyVerified != 16 {
		t.Fatalf("round-trip mismatch: %+v", rt)
	}

	var txt bytes.Buffer
	if err := proofbench.WriteText(&txt, rt); err != nil {
		t.Fatalf("WriteText: %v", err)
	}
	gotText := txt.String()
	for _, want := range []string{"golean.proofbench/v1", "active=22/100 (22.0%)", "hold=78/100", "fork_search", "6/6"} {
		if !strings.Contains(gotText, want) {
			t.Fatalf("WriteText missing %q:\n%s", want, gotText)
		}
	}
}

func TestPBEContractAndVerifierFunc(t *testing.T) {
	// Verify CheckBitVec32MidpointOverbroad refutes at (0x80000000, 0x80000000)
	// and passes non-vacuously when guarded.
	unGuarded := proofbench.CheckBitVec32MidpointOverbroad(false)
	if unGuarded.Status != challenge.StatusRefuted || unGuarded.Witness == nil {
		t.Fatalf("expected unguarded midpoint refutation, got %+v", unGuarded)
	}
	if unGuarded.Witness.Inputs["a"] != "0x80000000" || unGuarded.Witness.Inputs["b"] != "0x80000000" {
		t.Fatalf("unexpected overflow witness inputs: %+v", unGuarded.Witness.Inputs)
	}
	guarded := proofbench.CheckBitVec32MidpointOverbroad(true)
	if guarded.Status != challenge.StatusPassed || guarded.NonVacuity == nil || !guarded.NonVacuity.Accepted {
		t.Fatalf("expected guarded midpoint non-vacuous pass, got %+v", guarded)
	}

	// Verify expired context returns CheckStatusInconclusive on KernelVerifier.
	kv := proofbench.NewKernelVerifier(t.TempDir(), []string{"BenchBase"})
	expiredCtx, cancel := context.WithDeadline(t.Context(), time.Now().Add(-time.Second))
	defer cancel()
	out, err := kv.Verify(expiredCtx, proofbench.Candidate{
		ID:           "timeout-1",
		Name:         "timeout",
		Statement:    "True",
		TacticScript: "trivial",
	})
	if !errors.Is(err, context.DeadlineExceeded) || out.Status != proofbench.CheckStatusInconclusive || out.Verified {
		t.Fatalf("expired context = (status=%q verified=%t err=%v), want inconclusive + DeadlineExceeded", out.Status, out.Verified, err)
	}
}

func TestPBEReplayWorkflow(t *testing.T) {
	if os.Getenv("GOLEAN_TEST_RELEASE") != "v4.37.1" {
		t.Skip("set GOLEAN_TEST_RELEASE=v4.37.1")
	}

	ctx := t.Context()
	proj, err := proofbench.MaterializeFixtureProject(ctx, t.TempDir(), "v4.37.1")
	if err != nil {
		t.Fatalf("Lean v4.37.1 fixture unavailable: %v", err)
	}

	kv := proofbench.NewKernelVerifier(proj.Root, proj.Modules)
	kv.OpenOptions.Toolchain = &proj.Toolchain
	kv.PreCheck = func(_ context.Context, c proofbench.Candidate) (*challenge.Result, error) {
		switch c.Name {
		case "midpointNaive":
			r := proofbench.CheckBitVec32MidpointOverbroad(false)
			return &r, nil
		case "midpointGuarded":
			r := proofbench.CheckBitVec32MidpointOverbroad(true)
			return &r, nil
		}
		return nil, nil
	}

	// 1. Overbroad midpointNaive is refuted before Lean with concrete overflow witness (0x80000000, 0x80000000).
	naiveOut, err := kv.Verify(ctx, proofbench.Candidate{
		ID:             "pbe-midpoint-naive",
		Name:           "midpointNaive",
		Statement:      "∀ (a b : BitVec 32), ((a + b) / 2#32).toNat = (a.toNat + b.toNat) / 2",
		TacticScript:   "intro a b; rfl",
		GrammarVersion: "bitvec32/v1",
	})
	if err != nil {
		t.Fatalf("Verify(midpointNaive): %v", err)
	}
	if naiveOut.Status != proofbench.CheckStatusRefuted || naiveOut.Verified || naiveOut.Witness == nil {
		t.Fatalf("expected refuted with witness for midpointNaive, got %+v", naiveOut)
	}
	if naiveOut.Witness.Inputs["a"] != "0x80000000" || naiveOut.Witness.Inputs["b"] != "0x80000000" {
		t.Fatalf("unexpected overflow witness: %+v", naiveOut.Witness)
	}

	// 2. Guarded BitVec 32 midpoint candidate: finite pre-check passes non-vacuously
	//    AND Lean 4.37.1 kernel independently proves it with 0 axioms and no sorry!
	guardedOut, err := kv.Verify(ctx, proofbench.Candidate{
		ID:        "pbe-midpoint-guarded",
		Name:      "midpointGuarded",
		Statement: "∀ (a b : BitVec 32), a.toNat + b.toNat < 2 ^ 32 → ((a + b) / 2#32).toNat = (a.toNat + b.toNat) / 2",
		TacticScript: strings.Join([]string{
			"intro a b h",
			"rw [BitVec.toNat_udiv, BitVec.toNat_add, BitVec.toNat_ofNat]",
			"rw [Nat.mod_eq_of_lt h]",
		}, "\n"),
		GrammarVersion: "bitvec32/v1",
	})
	if err != nil {
		t.Fatalf("Verify(midpointGuarded): %v", err)
	}
	if guardedOut.Status != proofbench.CheckStatusProved || !guardedOut.Verified || guardedOut.HasSorry || len(guardedOut.PolicyViolations) != 0 {
		t.Fatalf("expected core-axiom verified proof for midpointGuarded, got %+v", guardedOut)
	}
	if guardedOut.NonVacuity == nil || !guardedOut.NonVacuity.Accepted {
		t.Fatalf("expected non-vacuity report attached to midpointGuarded, got %+v", guardedOut.NonVacuity)
	}
	if guardedOut.StatementID == "" || guardedOut.BodyID == "" || guardedOut.ToolVersion != "v4.37.1" {
		t.Fatalf("missing provenance/IDs on midpointGuarded: %+v", guardedOut)
	}

	// 3. Binary diagram equality calc replay candidate verified live on Lean 4.37.1 (0 axioms, no sorry).
	const binStmt = "∀ (Tree Law Support Prediction : Type) " +
		"(joint : Tree → Law) (support : Tree → Support) (decode : Support → Law) " +
		"(first : Law → Prediction) (root : Tree → Prediction) " +
		"(h1 : ∀ x, decode (support x) = joint x) " +
		"(h2 : ∀ x, first (joint x) = root x) (x : Tree), " +
		"first (decode (support x)) = root x"
	calcOut, err := kv.Verify(ctx, proofbench.Candidate{
		ID:        "pbe-binary-calc",
		Name:      "binaryDiagramCalc",
		Statement: binStmt,
		TacticScript: strings.Join([]string{
			"intro Tree Law Support Prediction joint support decode first root h1 h2 x",
			"calc",
			"  first (decode (support x)) = first (joint x) := congrArg (fun z => first z) (h1 x)",
			"  _ = root x := h2 x",
		}, "\n"),
		GrammarVersion: "equality-calc/v1",
	})
	if err != nil {
		t.Fatalf("Verify(binaryDiagramCalc): %v", err)
	}
	if calcOut.Status != proofbench.CheckStatusProved || !calcOut.Verified || calcOut.HasSorry || len(calcOut.Axioms) != 0 {
		t.Fatalf("expected 0-axiom verified proof for binaryDiagramCalc, got %+v", calcOut)
	}

	// 4. Deliberately mutated proof (Eq.symm corruption on congrArg step) rejected independently!
	mutOut, err := kv.Verify(ctx, proofbench.Candidate{
		ID:        "pbe-binary-calc-mutated",
		Name:      "binaryDiagramMutated",
		Statement: binStmt,
		TacticScript: strings.Join([]string{
			"intro Tree Law Support Prediction joint support decode first root h1 h2 x",
			"calc",
			"  first (decode (support x)) = first (joint x) := Eq.symm (congrArg (fun z => first z) (h1 x))",
			"  _ = root x := h2 x",
		}, "\n"),
		GrammarVersion: "equality-calc/v1",
	})
	if err != nil {
		t.Fatalf("Verify(mutated): %v", err)
	}
	if mutOut.Status != proofbench.CheckStatusRejectedProof || mutOut.Verified {
		t.Fatalf("expected rejected_proof for mutated candidate, got %+v", mutOut)
	}

	// 5. Sorry candidate explicitly rejected as rejected_sorry.
	sorryOut, err := kv.Verify(ctx, proofbench.Candidate{
		ID:           "pbe-sorry",
		Name:         "sorryCandidate",
		Statement:    "False",
		TacticScript: "sorry",
	})
	if err != nil {
		t.Fatalf("Verify(sorry): %v", err)
	}
	if sorryOut.Status != proofbench.CheckStatusRejectedSorry || !sorryOut.HasSorry || sorryOut.Verified {
		t.Fatalf("expected rejected_sorry, got %+v", sorryOut)
	}

	// 6. Disallowed custom axiom explicitly rejected as rejected_policy.
	policyOut, err := kv.Verify(ctx, proofbench.Candidate{
		ID:           "pbe-policy",
		Name:         "policyViolation",
		Statement:    "∀ (a b : Nat), a + b = b + a",
		TacticScript: "exact BenchBase.tainted_ax",
	})
	if err != nil {
		t.Fatalf("Verify(policy): %v", err)
	}
	if policyOut.Status != proofbench.CheckStatusRejectedPolicy || policyOut.Verified || !slices.Contains(policyOut.PolicyViolations, "BenchBase.tainted_ax") {
		t.Fatalf("expected rejected_policy for BenchBase.tainted_ax, got %+v", policyOut)
	}

	// 7. Tampered ExpectedStatementID rejected as statement_mismatch.
	mismatchOut, err := kv.Verify(ctx, proofbench.Candidate{
		ID:                  "pbe-stmt-mismatch",
		Name:                "statementMismatch",
		Statement:           binStmt,
		ExpectedStatementID: strings.Repeat("0", 64),
		TacticScript: strings.Join([]string{
			"intro Tree Law Support Prediction joint support decode first root h1 h2 x",
			"calc",
			"  first (decode (support x)) = first (joint x) := congrArg (fun z => first z) (h1 x)",
			"  _ = root x := h2 x",
		}, "\n"),
	})
	if err != nil {
		t.Fatalf("Verify(statementMismatch): %v", err)
	}
	if mismatchOut.Status != proofbench.CheckStatusStatementMismatch || mismatchOut.Verified {
		t.Fatalf("expected statement_mismatch, got %+v", mismatchOut)
	}

	t.Logf("PBE Replay Workflow verified on Lean %s: midpointNaive=%s(a=%s,b=%s) midpointGuarded=%s(axioms=%d) binaryCalc=%s(axioms=%d) mutated=%s sorry=%s policy=%s mismatch=%s",
		guardedOut.ToolVersion,
		naiveOut.Status, naiveOut.Witness.Inputs["a"], naiveOut.Witness.Inputs["b"],
		guardedOut.Status, len(guardedOut.Axioms),
		calcOut.Status, len(calcOut.Axioms),
		mutOut.Status, sorryOut.Status, policyOut.Status, mismatchOut.Status)
}

func TestProofBenchThreeArmQuick(t *testing.T) {
	if os.Getenv("GOLEAN_TEST_RELEASE") != "v4.37.1" {
		t.Skip("set GOLEAN_TEST_RELEASE=v4.37.1")
	}

	ctx := t.Context()
	proj, err := proofbench.MaterializeFixtureProject(ctx, t.TempDir(), "v4.37.1")
	if err != nil {
		t.Fatalf("Lean v4.37.1 fixture unavailable: %v", err)
	}

	suite := proofbench.DefaultSuite()
	only := []string{
		"synth-eq-01",      // train positive (pbe binary calc)
		"alg-cancel-w3-01", // heldout positive (ct width-3)
		"neg-ctrl-03",      // train neg control (policy rejection)
	}

	rep, err := proofbench.Run(ctx, proj.Root, suite, proofbench.RunOptions{
		Modules:   proj.Modules,
		Toolchain: &proj.Toolchain,
		Seed:      7,
		OnlyIDs:   only,
	})
	if err != nil {
		t.Fatalf("proofbench.Run(quick): %v", err)
	}
	if len(rep.Arms) != 3 {
		t.Fatalf("expected 3 arms, got %d", len(rep.Arms))
	}

	var txt bytes.Buffer
	if err := proofbench.WriteText(&txt, rep); err != nil {
		t.Fatalf("WriteText: %v", err)
	}
	t.Logf("\n%s", txt.String())

	for _, ar := range rep.Arms {
		if ar.ActiveAttempted != len(only) || ar.HoldSkipped != 78 || ar.TotalTarget != 100 {
			t.Fatalf("arm %s counts mismatch: %+v", ar.Arm, ar)
		}
		if ar.TrainSolved != 1 || ar.HeldoutSolved != 1 || ar.UniqueFreshlyVerified != 2 {
			t.Fatalf("arm %s solve counts mismatch: train=%d heldout=%d unique=%d outcomes=%+v",
				ar.Arm, ar.TrainSolved, ar.HeldoutSolved, ar.UniqueFreshlyVerified, ar.Outcomes)
		}
		if ar.NegativeControlsDetected != 1 || ar.NegativeControlsTotal != 1 {
			t.Fatalf("arm %s neg controls mismatch: %d/%d outcomes=%+v",
				ar.Arm, ar.NegativeControlsDetected, ar.NegativeControlsTotal, ar.Outcomes)
		}
		if ar.Failed != 0 || ar.Inconclusive != 0 || ar.Unsupported != 0 {
			t.Fatalf("arm %s unexpected failures: failed=%d inconclusive=%d unsupported=%d",
				ar.Arm, ar.Failed, ar.Inconclusive, ar.Unsupported)
		}
	}
}

// TestProofBenchThreeArmSlice executes the complete 22-active / 78-hold
// 100-obligation benchmark suite across all 3 arms (file_loop, warm_checker,
// fork_search) on Lean 4.37.1 under matched budgets.
// Run with: GOLEAN_BENCH_PROOFBENCH=1 GOWORK=off go test -v -count=1 -timeout 10m -run TestProofBenchThreeArmSlice ./exp/proofbench
func TestProofBenchThreeArmSlice(t *testing.T) {
	if os.Getenv("GOLEAN_BENCH_PROOFBENCH") != "1" {
		t.Skip("set GOLEAN_BENCH_PROOFBENCH=1 to run full 3-arm proofbench slice")
	}
	ctx := t.Context()
	proj, err := proofbench.MaterializeFixtureProject(ctx, t.TempDir(), "v4.37.1")
	if err != nil {
		t.Fatalf("MaterializeFixtureProject: %v", err)
	}

	suite := proofbench.DefaultSuite()
	if err := suite.Validate(); err != nil {
		t.Fatalf("suite.Validate: %v", err)
	}

	rep, err := proofbench.Run(ctx, proj.Root, suite, proofbench.RunOptions{
		Modules:   proj.Modules,
		Toolchain: &proj.Toolchain,
		Budget:    proofbench.DefaultRunBudget(),
		Seed:      20261227,
	})
	if err != nil {
		t.Fatalf("proofbench.Run: %v", err)
	}

	var txt bytes.Buffer
	if err := proofbench.WriteText(&txt, rep); err != nil {
		t.Fatalf("WriteText: %v", err)
	}
	t.Logf("\n%s", txt.String())

	var jsonBuf bytes.Buffer
	if err := proofbench.WriteJSON(&jsonBuf, rep); err != nil {
		t.Fatalf("WriteJSON: %v", err)
	}
	if _, err := proofbench.ReadJSON(&jsonBuf); err != nil {
		t.Fatalf("ReadJSON round-trip: %v", err)
	}

	for _, ar := range rep.Arms {
		t.Logf("arm=%s total=%s cold=%s p50=%s p95=%s verified=%d (train=%d heldout=%d) neg=%d/%d failed=%d inconclusive=%d proofs/hr=%.1f coverage=%.1f%%",
			ar.Arm,
			time.Duration(ar.TotalElapsedNS).Round(time.Millisecond),
			time.Duration(ar.ColdStartupNS).Round(time.Millisecond),
			time.Duration(ar.WarmP50NS).Round(time.Microsecond),
			time.Duration(ar.WarmP95NS).Round(time.Microsecond),
			ar.UniqueFreshlyVerified, ar.TrainSolved, ar.HeldoutSolved,
			ar.NegativeControlsDetected, ar.NegativeControlsTotal,
			ar.Failed, ar.Inconclusive,
			ar.VerifiedProofsPerHour, ar.CoveragePct)

		if ar.ActiveAttempted != 22 || ar.HoldSkipped != 78 || ar.TotalTarget != 100 {
			t.Fatalf("arm %s active/hold mismatch: %d/%d/%d", ar.Arm, ar.ActiveAttempted, ar.HoldSkipped, ar.TotalTarget)
		}
		if ar.UniqueFreshlyVerified != 16 || ar.TrainSolved != 9 || ar.HeldoutSolved != 7 {
			for _, o := range ar.Outcomes {
				if !o.IsNegativeControl && o.Status != proofbench.OutcomeVerified {
					t.Errorf("arm %s unverified positive %s: status=%s diag=%s", ar.Arm, o.ObligationID, o.Status, o.Diagnostics)
				}
			}
			t.Fatalf("arm %s solve counts: unique=%d train=%d heldout=%d, want 16/9/7",
				ar.Arm, ar.UniqueFreshlyVerified, ar.TrainSolved, ar.HeldoutSolved)
		}
		if ar.NegativeControlsDetected != 6 || ar.NegativeControlsTotal != 6 {
			for _, o := range ar.Outcomes {
				if o.IsNegativeControl && !o.NegativeControlDetected {
					t.Errorf("arm %s missed negative control %s: got=%s want=%s diag=%s",
						ar.Arm, o.ObligationID, o.Status, o.ExpectedControlOutcome, o.Diagnostics)
				}
			}
			t.Fatalf("arm %s negative controls: %d/%d, want 6/6",
				ar.Arm, ar.NegativeControlsDetected, ar.NegativeControlsTotal)
		}
		if ar.Failed != 0 || ar.Inconclusive != 0 || ar.Unsupported != 0 {
			t.Fatalf("arm %s had failed=%d inconclusive=%d unsupported=%d", ar.Arm, ar.Failed, ar.Inconclusive, ar.Unsupported)
		}
	}

	// Verify fork_search trace attachment and target exclusion worked cleanly.
	for _, ar := range rep.Arms {
		if ar.Arm != proofbench.ArmForkSearch {
			continue
		}
		for _, o := range ar.Outcomes {
			if o.ObligationID == "prog-bool-01" {
				if slices.Contains(o.SearchHits, "BenchBase.helper_bool_not_and") {
					t.Fatalf("target exclusion failed: BenchBase.helper_bool_not_and appeared in SearchHits")
				}
			}
			if !o.IsNegativeControl && o.Trace == nil {
				t.Fatalf("fork_search outcome %s missing prooftrace.Trace", o.ObligationID)
			}
		}
	}
}
