package challenge_test

import (
	"context"
	"encoding/json"
	"errors"
	"reflect"
	"slices"
	"testing"
	"time"

	"github.com/tmc/golean/exp/challenge"
	"github.com/tmc/golean/exp/internal/axioms"
)

func TestRunPairedControls(t *testing.T) {
	results := challenge.RunPairedControls(context.Background())
	wantNames := []string{
		"missing_premise",
		"vacuous_guard",
		"wrong_mapping",
		"stale_result",
		"sorry",
		"distinguishing_suffix",
		"equality_mutation",
	}
	if len(results) != len(wantNames) {
		t.Fatalf("got %d paired controls, want %d", len(results), len(wantNames))
	}
	for i, pair := range results {
		if pair.ControlName != wantNames[i] {
			t.Errorf("pair[%d].ControlName = %q, want %q", i, pair.ControlName, wantNames[i])
		}
		if err := pair.Clean.Validate(); err != nil {
			t.Errorf("%s clean invalid: %v", pair.ControlName, err)
		}
		if err := pair.Mutation.Validate(); err != nil {
			t.Errorf("%s mutation invalid: %v", pair.ControlName, err)
		}
		if !pair.Passed {
			t.Errorf("%s did not pass: clean=%+v mutation=%+v", pair.ControlName, pair.Clean, pair.Mutation)
		}
		if pair.Clean.Status != challenge.StatusPassed {
			t.Errorf("%s clean status = %q, want %q", pair.ControlName, pair.Clean.Status, challenge.StatusPassed)
		}
		if pair.Clean.NonVacuity == nil || !pair.Clean.NonVacuity.Accepted {
			t.Errorf("%s clean non-vacuity not accepted: %+v", pair.ControlName, pair.Clean.NonVacuity)
		}
		if pair.Mutation.Status != challenge.StatusRefuted || !pair.Mutation.Detected {
			t.Errorf("%s mutation not refuted/detected: status=%q class=%q expected=%q detected=%t",
				pair.ControlName, pair.Mutation.Status, pair.Mutation.FailureClass, pair.Mutation.ExpectedFailure, pair.Mutation.Detected)
		}
		if pair.Mutation.Witness == nil {
			t.Errorf("%s mutation missing witness", pair.ControlName)
		}
	}
}

func TestEveryFailureClassCovered(t *testing.T) {
	ctx := context.Background()
	expiredCtx, cancel := context.WithDeadline(ctx, time.Now().Add(-time.Second))
	defer cancel()

	tests := []struct {
		name       string
		got        challenge.Result
		wantStatus challenge.Status
		wantClass  challenge.FailureClass
	}{
		{
			name: "missing_premise",
			got: challenge.CheckLeftCancel(
				challenge.FiniteFunc{DomainSize: 2, CodomainSize: 1, Map: []int{0, 0}},
				challenge.FiniteFunc{DomainSize: 1, CodomainSize: 2, Map: []int{0}},
				false,
			),
			wantStatus: challenge.StatusRefuted,
			wantClass:  challenge.FailureMissingPremise,
		},
		{
			name: "vacuous_guard",
			got: challenge.CheckGuardedBitVecLaw(
				func(a, b uint32) bool { return false },
				func(a, b uint32) uint32 { return a + b },
				func(a, b uint32) uint32 { return a + b },
				[][2]uint32{{0, 0}, {1, 2}},
			),
			wantStatus: challenge.StatusRefuted,
			wantClass:  challenge.FailureVacuousGuard,
		},
		{
			name: "wrong_mapping",
			got: challenge.CheckMapping(
				func(a, b uint32) (uint32, error) { return a & b, nil },
				func(a, b uint32) (uint32, error) { return a | b, nil },
				[][2]uint32{{0, 1}},
				ctx,
			),
			wantStatus: challenge.StatusRefuted,
			wantClass:  challenge.FailureWrongMapping,
		},
		{
			name: "stale_result",
			got: challenge.CheckKernelPolicy(
				"proved", nil, false, true, axioms.CoreAxiomPolicy(),
			),
			wantStatus: challenge.StatusRefuted,
			wantClass:  challenge.FailureStaleResult,
		},
		{
			name: "sorry",
			got: challenge.CheckKernelPolicy(
				"sorry", []string{"sorryAx"}, true, false, axioms.CoreAxiomPolicy(),
			),
			wantStatus: challenge.StatusRefuted,
			wantClass:  challenge.FailureSorry,
		},
		{
			name: "distinguishing_suffix",
			got: challenge.CheckPredictiveEquivalence(
				challenge.ForkSystem(), 0, 1, []bool{false, false},
			),
			wantStatus: challenge.StatusRefuted,
			wantClass:  challenge.FailureDistinguishingSuffix,
		},
		{
			name: "invalid_explanation",
			got: challenge.CheckKernelPolicy(
				"proved", []string{"Lean.trustCompiler"}, false, false, axioms.CoreAxiomPolicy(),
			),
			wantStatus: challenge.StatusRefuted,
			wantClass:  challenge.FailureInvalidExplanation,
		},
		{
			name: "timeout",
			got: challenge.CheckMapping(
				func(a, b uint32) (uint32, error) { return a & b, nil },
				func(a, b uint32) (uint32, error) { return a | b, nil },
				[][2]uint32{{0, 1}},
				expiredCtx,
			),
			wantStatus: challenge.StatusInconclusive,
			wantClass:  challenge.FailureTimeout,
		},
		{
			name: "eval_error",
			got: challenge.CheckMapping(
				func(a, b uint32) (uint32, error) { return a & b, nil },
				func(a, b uint32) (uint32, error) { return 0, errors.New("boom") },
				[][2]uint32{{0, 1}},
				ctx,
			),
			wantStatus: challenge.StatusInconclusive,
			wantClass:  challenge.FailureEvalError,
		},
	}

	seen := make(map[challenge.FailureClass]bool)
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if err := tc.got.Validate(); err != nil {
				t.Fatalf("Validate() error: %v", err)
			}
			if tc.got.Status != tc.wantStatus {
				t.Fatalf("Status = %q, want %q", tc.got.Status, tc.wantStatus)
			}
			if tc.got.FailureClass != tc.wantClass {
				t.Fatalf("FailureClass = %q, want %q", tc.got.FailureClass, tc.wantClass)
			}
			seen[tc.wantClass] = true
		})
	}
	if len(seen) != 9 {
		t.Fatalf("covered %d failure classes, want all 9", len(seen))
	}
}

func TestFiniteFuncAndLeftCancel(t *testing.T) {
	g := challenge.FiniteFunc{DomainSize: 1, CodomainSize: 2, Map: []int{0}}
	f := challenge.FiniteFunc{DomainSize: 2, CodomainSize: 1, Map: []int{0, 0}}

	if err := g.Validate(); err != nil {
		t.Fatalf("g.Validate() = %v", err)
	}
	if err := f.Validate(); err != nil {
		t.Fatalf("f.Validate() = %v", err)
	}
	if !g.IsInjective() || g.IsSurjective() {
		t.Fatalf("g injectivity=%t surjectivity=%t, want true/false", g.IsInjective(), g.IsSurjective())
	}
	if f.IsInjective() || !f.IsSurjective() {
		t.Fatalf("f injectivity=%t surjectivity=%t, want false/true", f.IsInjective(), f.IsSurjective())
	}
	fg, err := challenge.Compose(f, g)
	if err != nil {
		t.Fatalf("Compose(f, g) error: %v", err)
	}
	if !fg.IsInjective() {
		t.Fatalf("f∘g should be injective: %+v", fg)
	}

	// Missing premise refuted on canonical minimal countermodel.
	ref := challenge.CheckLeftCancel(f, g, false)
	if ref.Status != challenge.StatusRefuted || ref.FailureClass != challenge.FailureMissingPremise {
		t.Fatalf("CheckLeftCancel(false) = (%q, %q), want (refuted, missing_premise)", ref.Status, ref.FailureClass)
	}
	if ref.Witness == nil || !ref.Witness.PremisesHeld || ref.Witness.ConclusionHeld {
		t.Fatalf("unexpected countermodel witness: %+v", ref.Witness)
	}
	if ref.Witness.Domain != "A=1,B=2,C=1" {
		t.Fatalf("Witness.Domain = %q, want A=1,B=2,C=1", ref.Witness.Domain)
	}

	// Exhaustive search up to size 3 (1,618 width-2 chains).
	searchMut := challenge.SearchLeftCancel(context.Background(), 3, false)
	if searchMut.Status != challenge.StatusRefuted || searchMut.FailureClass != challenge.FailureMissingPremise {
		t.Fatalf("SearchLeftCancel(3, false) = (%q, %q)", searchMut.Status, searchMut.FailureClass)
	}
	if searchMut.Witness == nil || searchMut.Witness.Domain != "A=1,B=2,C=1" {
		t.Fatalf("expected minimal countermodel A=1,B=2,C=1, got %+v", searchMut.Witness)
	}

	searchClean := challenge.SearchLeftCancel(context.Background(), 3, true)
	if searchClean.Status != challenge.StatusPassed {
		t.Fatalf("SearchLeftCancel(3, true) status = %q, want passed", searchClean.Status)
	}
	if searchClean.NonVacuity == nil || !searchClean.NonVacuity.Accepted {
		t.Fatalf("SearchLeftCancel(3, true) non-vacuity = %+v", searchClean.NonVacuity)
	}
	if searchClean.NonVacuity.TotalChecked != 1618 {
		t.Fatalf("TotalChecked = %d, want 1618", searchClean.NonVacuity.TotalChecked)
	}
	if searchClean.NonVacuity.SatisfyingCount == 0 {
		t.Fatalf("expected non-zero satisfying count")
	}

	// Invalid composition returns StatusInconclusive with FailureEvalError.
	bad := challenge.CheckLeftCancel(
		challenge.FiniteFunc{DomainSize: 3, CodomainSize: 1, Map: []int{0, 0, 0}},
		g,
		false,
	)
	if bad.Status != challenge.StatusInconclusive || bad.FailureClass != challenge.FailureEvalError {
		t.Fatalf("invalid composition returned (%q, %q), want (inconclusive, eval_error)", bad.Status, bad.FailureClass)
	}
}

func TestGuardedBitVecLaws(t *testing.T) {
	midpointNaive := func(a, b uint32) uint32 { return (a + b) / 2 }
	midpointExact := func(a, b uint32) uint32 { return uint32((uint64(a) + uint64(b)) / 2) }
	alignUpFast := func(x, align uint32) uint32 { return (x + (align - 1)) &^ (align - 1) }
	alignUpSpec := func(x, align uint32) uint32 {
		if align == 0 {
			return 0
		}
		rem := x % align
		if rem == 0 {
			return x
		}
		return x + (align - rem)
	}

	pairs := [][2]uint32{
		{0, 0},
		{1, 7},
		{10, 20},
		{0x80000000, 0x80000000},
		{0xffffffff, 1},
	}

	// Overbroad unguarded midpointNaive overflows at (0x80000000, 0x80000000).
	unguarded := challenge.CheckGuardedBitVecLaw(nil, midpointNaive, midpointExact, pairs)
	if unguarded.Status != challenge.StatusRefuted || unguarded.FailureClass != challenge.FailureMissingPremise {
		t.Fatalf("unguarded midpoint = (%q, %q), want (refuted, missing_premise)", unguarded.Status, unguarded.FailureClass)
	}
	if unguarded.Witness == nil ||
		unguarded.Witness.Inputs["a"] != "0x80000000" ||
		unguarded.Witness.Inputs["b"] != "0x80000000" ||
		unguarded.Witness.Expected != "0x80000000" ||
		unguarded.Witness.Observed != "0x00000000" {
		t.Fatalf("unexpected midpoint overflow witness: %+v", unguarded.Witness)
	}

	// Clean non-vacuous guarded midpoint passes.
	guardedMid := challenge.CheckGuardedBitVecLaw(
		func(a, b uint32) bool { return a+b >= a },
		midpointNaive,
		midpointExact,
		pairs,
	)
	if guardedMid.Status != challenge.StatusPassed || guardedMid.NonVacuity == nil || !guardedMid.NonVacuity.Accepted {
		t.Fatalf("guarded midpoint failed: %+v", guardedMid)
	}

	// Clean non-vacuous guarded align-up passes.
	alignPairs := [][2]uint32{{0, 0}, {1, 3}, {0, 8}, {7, 8}, {9, 16}, {0xffffffff, 8}}
	guardedAlign := challenge.CheckGuardedBitVecLaw(
		func(x, align uint32) bool { return align != 0 && align&(align-1) == 0 && x+(align-1) >= x },
		alignUpFast,
		alignUpSpec,
		alignPairs,
	)
	if guardedAlign.Status != challenge.StatusPassed || guardedAlign.NonVacuity == nil || !guardedAlign.NonVacuity.Accepted {
		t.Fatalf("guarded alignUp failed: %+v", guardedAlign)
	}

	// Vacuous guard is refuted with FailureVacuousGuard.
	vac := challenge.CheckGuardedBitVecLaw(
		func(a, b uint32) bool { return a > b && b > a },
		midpointNaive,
		midpointExact,
		pairs,
	)
	if vac.Status != challenge.StatusRefuted || vac.FailureClass != challenge.FailureVacuousGuard {
		t.Fatalf("vacuous guard = (%q, %q), want (refuted, vacuous_guard)", vac.Status, vac.FailureClass)
	}
	if vac.NonVacuity == nil || vac.NonVacuity.Accepted || vac.NonVacuity.SatisfyingCount != 0 {
		t.Fatalf("unexpected vacuous report: %+v", vac.NonVacuity)
	}
}

func TestCheckMappingAndTimeoutSoundness(t *testing.T) {
	ctx := context.Background()
	refShift := func(a, b uint32) (uint32, error) { return a << (b & 7), nil }
	wrongShift := func(a, b uint32) (uint32, error) { return a << ((b + 1) & 7), nil }

	// Clean mapping passes.
	clean := challenge.CheckMapping(refShift, refShift, [][2]uint32{{1, 0}, {3, 2}}, ctx)
	if clean.Status != challenge.StatusPassed {
		t.Fatalf("clean mapping status = %q, want passed", clean.Status)
	}

	// Wrong shift refuted with exact witness.
	wrong := challenge.CheckMapping(refShift, wrongShift, [][2]uint32{{1, 0}}, ctx)
	if wrong.Status != challenge.StatusRefuted || wrong.FailureClass != challenge.FailureWrongMapping {
		t.Fatalf("wrong shift = (%q, %q), want (refuted, wrong_mapping)", wrong.Status, wrong.FailureClass)
	}
	if wrong.Witness == nil || wrong.Witness.Expected != "0x00000001" || wrong.Witness.Observed != "0x00000002" {
		t.Fatalf("unexpected shift witness: %+v", wrong.Witness)
	}

	// VerifyTimeoutInconclusive must NEVER return StatusRefuted or StatusPassed.
	timeoutRes := challenge.VerifyTimeoutInconclusive(ctx)
	if err := timeoutRes.Validate(); err != nil {
		t.Fatalf("VerifyTimeoutInconclusive invalid: %v", err)
	}
	if timeoutRes.Status != challenge.StatusInconclusive || timeoutRes.FailureClass != challenge.FailureTimeout || !timeoutRes.Detected {
		t.Fatalf("VerifyTimeoutInconclusive = %+v", timeoutRes)
	}

	// Candidate returning context.DeadlineExceeded must also be StatusInconclusive/FailureTimeout.
	candTimeout := challenge.CheckMapping(
		refShift,
		func(a, b uint32) (uint32, error) { return 0, context.DeadlineExceeded },
		[][2]uint32{{1, 1}},
		ctx,
	)
	if candTimeout.Status != challenge.StatusInconclusive || candTimeout.FailureClass != challenge.FailureTimeout {
		t.Fatalf("candTimeout = (%q, %q), want (inconclusive, timeout)", candTimeout.Status, candTimeout.FailureClass)
	}

	// Canceled context must be StatusInconclusive, never StatusRefuted.
	cancelCtx, cancel := context.WithCancel(ctx)
	cancel()
	canceled := challenge.CheckMapping(refShift, wrongShift, [][2]uint32{{1, 0}}, cancelCtx)
	if canceled.Status != challenge.StatusInconclusive {
		t.Fatalf("canceled context status = %q, want inconclusive", canceled.Status)
	}
}

func TestPredictiveEquivalence(t *testing.T) {
	fork := challenge.ForkSystem()
	// Verify 1-step weights are identical for states 0 and 1 (one_step_insufficient).
	for _, sym := range []bool{false, true} {
		m0, err := fork.Mass(0, []bool{sym})
		if err != nil {
			t.Fatal(err)
		}
		m1, err := fork.Mass(1, []bool{sym})
		if err != nil {
			t.Fatal(err)
		}
		if m0 != m1 {
			t.Fatalf("fork 1-step weights differed on %t: %d vs %d", sym, m0, m1)
		}
	}

	// Explicit distinguishing trace [false, false].
	rFork := challenge.CheckPredictiveEquivalence(fork, 0, 1, []bool{false, false})
	if rFork.Status != challenge.StatusRefuted || rFork.FailureClass != challenge.FailureDistinguishingSuffix {
		t.Fatalf("fork explicit trace = (%q, %q)", rFork.Status, rFork.FailureClass)
	}
	if rFork.Witness == nil || !slices.Equal(rFork.Witness.Suffix, []bool{false, false}) {
		t.Fatalf("fork suffix = %+v, want [false false]", rFork.Witness)
	}

	// Even when caller only probes 1-step [false], exact BFS still refutes with [false, false].
	rForkOneStep := challenge.CheckPredictiveEquivalence(fork, 0, 1, []bool{false})
	if rForkOneStep.Status != challenge.StatusRefuted || !slices.Equal(rForkOneStep.Witness.Suffix, []bool{false, false}) {
		t.Fatalf("fork 1-step probe = %+v", rForkOneStep)
	}

	// Hidden system: 0 and 1 are predictively equivalent despite diverging on weight-0 true.
	hidden := challenge.HiddenSystem()
	rHidden := challenge.CheckPredictiveEquivalence(hidden, 0, 1, nil)
	if rHidden.Status != challenge.StatusPassed {
		t.Fatalf("hidden(0, 1) status = %q, want passed", rHidden.Status)
	}
	if hidden.Weight[0][1] != 0 {
		t.Fatalf("hidden weight(0, true) = %d, want 0", hidden.Weight[0][1])
	}
	// Successors on true (0 vs 2) are NOT equivalent (zero_weight theorem).
	rHiddenSucc := challenge.CheckPredictiveEquivalence(hidden, hidden.Next[0][1], hidden.Next[1][1], nil)
	if rHiddenSucc.Status != challenge.StatusRefuted || rHiddenSucc.FailureClass != challenge.FailureDistinguishingSuffix {
		t.Fatalf("hidden successors = (%q, %q), want refuted/distinguishing_suffix", rHiddenSucc.Status, rHiddenSucc.FailureClass)
	}
}

func TestEqualityTableLaw(t *testing.T) {
	tables := challenge.BinaryDiagramTables()

	validEqs := []struct {
		name string
		lhs  []string
		rhs  []string
	}{
		{"decode_support_eq_joint", []string{"support", "decode"}, []string{"joint"}},
		{"first_joint_eq_root", []string{"joint", "first"}, []string{"root"}},
		{"first_decode_support_eq_root", []string{"support", "decode", "first"}, []string{"root"}},
	}
	for _, tc := range validEqs {
		t.Run(tc.name, func(t *testing.T) {
			r := challenge.CheckEqualityLaw(tables, tc.lhs, tc.rhs)
			if r.Status != challenge.StatusPassed {
				t.Fatalf("Status = %q, want passed (diag=%q, witness=%+v)", r.Status, r.Diagnostics, r.Witness)
			}
			if r.NonVacuity == nil || r.NonVacuity.TotalChecked != 27 || !r.NonVacuity.Accepted {
				t.Fatalf("NonVacuity = %+v", r.NonVacuity)
			}
		})
	}

	// Mutate one entry in support and verify refutation.
	mutated := challenge.BinaryDiagramTables()
	mutated["support"][5] = 3
	rMut := challenge.CheckEqualityLaw(mutated, []string{"support", "decode"}, []string{"joint"})
	if rMut.Status != challenge.StatusRefuted || rMut.FailureClass != challenge.FailureInvalidExplanation {
		t.Fatalf("mutated equality = (%q, %q), want (refuted, invalid_explanation)", rMut.Status, rMut.FailureClass)
	}
	if rMut.Witness == nil || rMut.Witness.Inputs["x"] != "5" {
		t.Fatalf("expected counterexample at x=5, got %+v", rMut.Witness)
	}

	// Unknown table returns StatusInconclusive with FailureEvalError.
	rBad := challenge.CheckEqualityLaw(tables, []string{"missing"}, []string{"root"})
	if rBad.Status != challenge.StatusInconclusive || rBad.FailureClass != challenge.FailureEvalError {
		t.Fatalf("missing table = (%q, %q), want (inconclusive, eval_error)", rBad.Status, rBad.FailureClass)
	}
}

func TestCheckKernelPolicy(t *testing.T) {
	core := challenge.CoreAxiomPolicy()
	tests := []struct {
		name       string
		status     string
		axioms     []string
		hasSorry   bool
		stale      bool
		policy     axioms.AxiomPolicy
		wantStatus challenge.Status
		wantClass  challenge.FailureClass
	}{
		{
			name:       "clean_zero_axioms",
			status:     "proved",
			policy:     core,
			wantStatus: challenge.StatusPassed,
		},
		{
			name:       "clean_core_axioms",
			status:     "external_verifier_passed",
			axioms:     []string{"propext", "Classical.choice", "Quot.sound"},
			policy:     core,
			wantStatus: challenge.StatusPassed,
		},
		{
			name:       "stale_rejected",
			status:     "proved",
			stale:      true,
			policy:     core,
			wantStatus: challenge.StatusRefuted,
			wantClass:  challenge.FailureStaleResult,
		},
		{
			name:       "sorry_flag_rejected",
			status:     "proved",
			hasSorry:   true,
			policy:     core,
			wantStatus: challenge.StatusRefuted,
			wantClass:  challenge.FailureSorry,
		},
		{
			name:       "sorryAx_rejected_even_if_listed_custom",
			status:     "proved",
			axioms:     []string{"sorryAx"},
			policy:     axioms.AxiomPolicy{AllowCore: true, AllowCustom: []string{"sorryAx"}},
			wantStatus: challenge.StatusRefuted,
			wantClass:  challenge.FailureSorry,
		},
		{
			name:       "compiler_axiom_rejected_under_core",
			status:     "proved",
			axioms:     []string{"Foo._native.bv_decide.ax_0"},
			policy:     core,
			wantStatus: challenge.StatusRefuted,
			wantClass:  challenge.FailureInvalidExplanation,
		},
		{
			name:       "compiler_axiom_allowed_when_enabled",
			status:     "proved",
			axioms:     []string{"Foo._native.bv_decide.ax_0"},
			policy:     axioms.AxiomPolicy{AllowCore: true, AllowCompiler: true},
			wantStatus: challenge.StatusPassed,
		},
		{
			name:       "invalid_proof_rejected",
			status:     "invalid_proof",
			policy:     core,
			wantStatus: challenge.StatusRefuted,
			wantClass:  challenge.FailureInvalidExplanation,
		},
		{
			name:       "timeout_inconclusive",
			status:     "timeout",
			policy:     core,
			wantStatus: challenge.StatusInconclusive,
			wantClass:  challenge.FailureTimeout,
		},
		{
			name:       "unchecked_inconclusive",
			status:     "unchecked",
			policy:     core,
			wantStatus: challenge.StatusInconclusive,
			wantClass:  challenge.FailureEvalError,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			r := challenge.CheckKernelPolicy(tc.status, tc.axioms, tc.hasSorry, tc.stale, tc.policy)
			if err := r.Validate(); err != nil {
				t.Fatalf("Validate() error: %v", err)
			}
			if r.Status != tc.wantStatus || r.FailureClass != tc.wantClass {
				t.Fatalf("got (%q, %q), want (%q, %q)", r.Status, r.FailureClass, tc.wantStatus, tc.wantClass)
			}
		})
	}
}

func TestDeterministicReplayAndTapeLink(t *testing.T) {
	ctx := context.Background()
	run1 := challenge.RunPairedControls(ctx)
	run2 := challenge.RunPairedControls(ctx)
	if len(run1) != len(run2) {
		t.Fatalf("non-deterministic control count: %d vs %d", len(run1), len(run2))
	}
	for i := range run1 {
		// Zero timing fields before exact structural comparison.
		run1[i].Clean.Elapsed = 0
		run1[i].Mutation.Elapsed = 0
		run2[i].Clean.Elapsed = 0
		run2[i].Mutation.Elapsed = 0
		if !reflect.DeepEqual(run1[i], run2[i]) {
			t.Errorf("control %s not deterministic:\nrun1=%+v\nrun2=%+v", run1[i].ControlName, run1[i], run2[i])
		}
	}

	link := challenge.NewTapeLink([]byte{0x01, 0x02, 0x03}, []byte{0x01}, "ft1_demo", "testdata/fuzz/Demo", "rev1", 42)
	if link.OriginalTapeHex != "010203" || link.ReducedTapeHex != "01" || link.OriginalLen != 3 || link.ReducedLen != 1 {
		t.Fatalf("unexpected TapeLink: %+v", link)
	}
	if len(link.OriginalSHA256) != 64 || len(link.ReducedSHA256) != 64 {
		t.Fatalf("unexpected SHA256 lengths: %q, %q", link.OriginalSHA256, link.ReducedSHA256)
	}

	// JSON round-trip preserves witness and tape link.
	res := run1[0].Mutation
	res.Tape = link
	data, err := json.Marshal(res)
	if err != nil {
		t.Fatalf("json.Marshal: %v", err)
	}
	var decoded challenge.Result
	if err := json.Unmarshal(data, &decoded); err != nil {
		t.Fatalf("json.Unmarshal: %v", err)
	}
	if !reflect.DeepEqual(res, decoded) {
		t.Fatalf("JSON round-trip mismatch:\nwant=%+v\ngot =%+v", res, decoded)
	}
}

func TestResultValidateSoundness(t *testing.T) {
	badResults := []challenge.Result{
		{Status: challenge.StatusRefuted, FailureClass: challenge.FailureTimeout},
		{Status: challenge.StatusPassed, FailureClass: challenge.FailureTimeout},
		{Status: challenge.StatusRefuted, FailureClass: challenge.FailureEvalError},
		{Status: challenge.StatusPassed, FailureClass: challenge.FailureEvalError},
		{Status: challenge.StatusRefuted},
		{Status: challenge.Status("unknown")},
	}
	for i, r := range badResults {
		if err := r.Validate(); err == nil {
			t.Errorf("badResults[%d] (%+v) unexpectedly passed Validate()", i, r)
		}
	}
}

func TestEdgeCasesReturnInconclusive(t *testing.T) {
	expiredCtx, cancel := context.WithDeadline(context.Background(), time.Now().Add(-time.Second))
	defer cancel()

	// SearchLeftCancel timeout and invalid bound.
	rTimeout := challenge.SearchLeftCancel(expiredCtx, 3, true)
	if rTimeout.Status != challenge.StatusInconclusive || rTimeout.FailureClass != challenge.FailureTimeout {
		t.Errorf("SearchLeftCancel(expired) = (%q, %q), want (inconclusive, timeout)", rTimeout.Status, rTimeout.FailureClass)
	}
	rBadBound := challenge.SearchLeftCancel(context.Background(), 0, true)
	if rBadBound.Status != challenge.StatusInconclusive || rBadBound.FailureClass != challenge.FailureEvalError {
		t.Errorf("SearchLeftCancel(0) = (%q, %q), want (inconclusive, eval_error)", rBadBound.Status, rBadBound.FailureClass)
	}

	// CheckGuardedBitVecLaw nil function / empty pairs.
	rNilFn := challenge.CheckGuardedBitVecLaw(nil, nil, func(a, b uint32) uint32 { return a }, [][2]uint32{{1, 2}})
	if rNilFn.Status != challenge.StatusInconclusive || rNilFn.FailureClass != challenge.FailureEvalError {
		t.Errorf("CheckGuardedBitVecLaw(nil lhs) = (%q, %q)", rNilFn.Status, rNilFn.FailureClass)
	}
	rEmptyPairs := challenge.CheckGuardedBitVecLaw(nil, func(a, b uint32) uint32 { return a }, func(a, b uint32) uint32 { return a }, nil)
	if rEmptyPairs.Status != challenge.StatusInconclusive || rEmptyPairs.FailureClass != challenge.FailureEvalError {
		t.Errorf("CheckGuardedBitVecLaw(empty pairs) = (%q, %q)", rEmptyPairs.Status, rEmptyPairs.FailureClass)
	}

	// CheckPredictiveEquivalence invalid system and out-of-range state.
	rBadSys := challenge.CheckPredictiveEquivalence(challenge.PredictiveSystem{States: 0}, 0, 0, nil)
	if rBadSys.Status != challenge.StatusInconclusive || rBadSys.FailureClass != challenge.FailureEvalError {
		t.Errorf("CheckPredictiveEquivalence(bad sys) = (%q, %q)", rBadSys.Status, rBadSys.FailureClass)
	}
	rBadState := challenge.CheckPredictiveEquivalence(challenge.ForkSystem(), 0, 99, nil)
	if rBadState.Status != challenge.StatusInconclusive || rBadState.FailureClass != challenge.FailureEvalError {
		t.Errorf("CheckPredictiveEquivalence(bad state) = (%q, %q)", rBadState.Status, rBadState.FailureClass)
	}

	// CheckEqualityLaw domain mismatch and out-of-bounds table entry.
	tables := challenge.BinaryDiagramTables()
	rDomMismatch := challenge.CheckEqualityLaw(tables, []string{"decode"}, []string{"root"})
	if rDomMismatch.Status != challenge.StatusInconclusive || rDomMismatch.FailureClass != challenge.FailureEvalError {
		t.Errorf("CheckEqualityLaw(domain mismatch) = (%q, %q)", rDomMismatch.Status, rDomMismatch.FailureClass)
	}
	oobTables := challenge.BinaryDiagramTables()
	oobTables["support"][0] = 999
	rOOB := challenge.CheckEqualityLaw(oobTables, []string{"support", "decode"}, []string{"joint"})
	if rOOB.Status != challenge.StatusInconclusive || rOOB.FailureClass != challenge.FailureEvalError {
		t.Errorf("CheckEqualityLaw(oob) = (%q, %q)", rOOB.Status, rOOB.FailureClass)
	}
}
