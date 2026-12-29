package fuzztape_test

import (
	"path/filepath"
	"slices"
	"testing"

	ft "github.com/tmc/fuzztape"
	ftcorpus "github.com/tmc/fuzztape/corpus"
	"github.com/tmc/golean/exp/challenge"
	expft "github.com/tmc/golean/exp/fuzztape"
	"github.com/tmc/golean/exp/prooftrace"
)

func TestRefuteMissingPremiseLeftCancel(t *testing.T) {
	corpusDir := filepath.Join(t.TempDir(), "corpus_left_cancel")

	// Missing premise: Injective(f ∘ g) -> Injective(f) over sizes 1..4.
	out, err := expft.RefuteLeftCancel("TestRefuteMissingPremiseLeftCancel", 1001, 4, 512, false, corpusDir)
	if err != nil {
		t.Fatalf("RefuteLeftCancel(missing premise): %v", err)
	}
	if !out.Found {
		t.Fatal("expected countermodel for missing-premise left cancellation")
	}
	if err := out.ReducedResult.Validate(); err != nil {
		t.Fatalf("ReducedResult.Validate: %v", err)
	}
	if out.ReducedResult.Status != challenge.StatusRefuted || out.ReducedResult.FailureClass != challenge.FailureMissingPremise {
		t.Fatalf("unexpected reduced result: %+v", out.ReducedResult)
	}
	if out.ReducedResult.Witness == nil || !out.ReducedResult.Witness.PremisesHeld || out.ReducedResult.Witness.ConclusionHeld {
		t.Fatalf("reduced witness must preserve PremisesHeld && !ConclusionHeld: %+v", out.ReducedResult.Witness)
	}
	if len(out.ReducedTape) >= len(out.OriginalTape) {
		t.Fatalf("expected tape shrink: orig=%d bytes reduced=%d bytes", len(out.OriginalTape), len(out.ReducedTape))
	}
	if out.ReducedInput.DomainSum() > out.OriginalInput.DomainSum() {
		t.Fatalf("expected domain sum not to grow: orig=%d reduced=%d", out.OriginalInput.DomainSum(), out.ReducedInput.DomainSum())
	}
	// Minimal countermodel for Injective(f ∘ g) -> Injective(f) has |A|+|B|+|C| = 1+2+1 = 4.
	if out.ReducedInput.DomainSum() > 5 {
		t.Fatalf("expected tight shrunk domain sum (<=5), got %d (A=%d B=%d C=%d)",
			out.ReducedInput.DomainSum(), out.ReducedInput.G.DomainSize, out.ReducedInput.F.DomainSize, out.ReducedInput.F.CodomainSize)
	}

	// Verify independent replay, corpus persistence, TapeLink, and JSON TraceArtifact.
	if out.ReplayResult.Status != challenge.StatusRefuted || !out.ReplayResult.Witness.PremisesHeld || out.ReplayResult.Witness.ConclusionHeld {
		t.Fatalf("independent replay did not match: %+v", out.ReplayResult)
	}
	verifyRefutationArtifacts(t, out.OriginalTape, out.ReducedTape, out.OriginalCorpus, out.ReducedCorpus, out.ReplayToken, out.TapeLink, out.Trace)

	// Paired clean control: Injective(f ∘ g) ∧ Surjective(g) -> Injective(f) must produce 0 falsifications + nonvacuity witness.
	clean, err := expft.RefuteLeftCancel("TestRefuteMissingPremiseLeftCancel/clean", 1001, 4, 512, true, "")
	if err != nil {
		t.Fatalf("RefuteLeftCancel(clean control): %v", err)
	}
	if clean.Found {
		t.Fatalf("false alarm on clean left-cancellation control: %+v", clean.ReducedResult)
	}
	if clean.NonVacuity == nil || !clean.NonVacuity.Accepted || clean.NonVacuity.SatisfyingCount == 0 {
		t.Fatalf("expected non-vacuity witness on clean control, got %+v", clean.NonVacuity)
	}

	t.Logf("left_cancel shrink: tape %d -> %d bytes, domain sum %d (A=%d,B=%d,C=%d) -> %d (A=%d,B=%d,C=%d); clean control: 0 falsifications, %d/%d non-vacuous",
		len(out.OriginalTape), len(out.ReducedTape),
		out.OriginalInput.DomainSum(), out.OriginalInput.G.DomainSize, out.OriginalInput.F.DomainSize, out.OriginalInput.F.CodomainSize,
		out.ReducedInput.DomainSum(), out.ReducedInput.G.DomainSize, out.ReducedInput.F.DomainSize, out.ReducedInput.F.CodomainSize,
		clean.NonVacuity.SatisfyingCount, clean.NonVacuity.TotalChecked)
}

func TestRefuteBitVecMidpointAndVacuousGuard(t *testing.T) {
	corpusDir := filepath.Join(t.TempDir(), "corpus_bitvec")

	// 1. Unguarded midpointNaive vs midpointExact: falsify, shrink preserving overflow mismatch, replay.
	out, err := expft.RefuteBitVecMidpoint("TestRefuteBitVecMidpointAndVacuousGuard", 2002, 512, nil, corpusDir)
	if err != nil {
		t.Fatalf("RefuteBitVecMidpoint(unguarded): %v", err)
	}
	if !out.Found {
		t.Fatal("expected overflow counterexample for unguarded midpointNaive")
	}
	if len(out.ReducedTape) >= len(out.OriginalTape) {
		t.Fatalf("expected tape shrink: orig=%d reduced=%d", len(out.OriginalTape), len(out.ReducedTape))
	}
	a, b := out.ReducedInput[0], out.ReducedInput[1]
	if a+b >= a {
		t.Fatalf("shrunk counterexample (%#x, %#x) does not trigger uint32 addition overflow", a, b)
	}
	verifyRefutationArtifacts(t, out.OriginalTape, out.ReducedTape, out.OriginalCorpus, out.ReducedCorpus, out.ReplayToken, out.TapeLink, out.Trace)

	// 2. Reject vacuous guard over typed fuzztape-generated uint32 pairs.
	gen := expft.GenBitVecPair()
	tape := ft.New([]byte{1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20})
	pairs := make([][2]uint32, 32)
	for i := range pairs {
		pairs[i] = gen(tape)
	}
	midpointNaive := func(x, y uint32) uint32 { return (x + y) / 2 }
	midpointExact := func(x, y uint32) uint32 { return uint32((uint64(x) + uint64(y)) / 2) }
	vacuousGuard := func(x, y uint32) bool { return x < y && y < x }
	vacRes := challenge.CheckGuardedBitVecLaw(vacuousGuard, midpointNaive, midpointExact, pairs)
	if vacRes.Status != challenge.StatusRefuted || vacRes.FailureClass != challenge.FailureVacuousGuard {
		t.Fatalf("expected FailureVacuousGuard for unsatisfiable guard, got %+v", vacRes)
	}
	if vacRes.NonVacuity == nil || vacRes.NonVacuity.Accepted {
		t.Fatalf("expected vacuous NonVacuity report, got %+v", vacRes.NonVacuity)
	}

	// 3. Paired non-vacuous guarded control: a+b >= a passes with 0 falsifications and non-vacuity witness.
	nonOverflowGuard := func(x, y uint32) bool { return x+y >= x }
	clean, err := expft.RefuteBitVecMidpoint("TestRefuteBitVecMidpointAndVacuousGuard/clean", 2002, 512, nonOverflowGuard, "")
	if err != nil {
		t.Fatalf("RefuteBitVecMidpoint(clean): %v", err)
	}
	if clean.Found {
		t.Fatalf("false alarm on guarded midpoint control: %+v", clean.ReducedResult)
	}
	if clean.NonVacuity == nil || !clean.NonVacuity.Accepted || clean.NonVacuity.SatisfyingCount == 0 {
		t.Fatalf("expected non-vacuity witness on guarded midpoint control: %+v", clean.NonVacuity)
	}

	t.Logf("bitvec midpoint shrink: tape %d -> %d bytes, witness (0x%08x, 0x%08x) -> (0x%08x, 0x%08x); vacuous guard rejected; clean control: 0 falsifications, %d/%d non-vacuous",
		len(out.OriginalTape), len(out.ReducedTape),
		out.OriginalInput[0], out.OriginalInput[1], a, b,
		clean.NonVacuity.SatisfyingCount, clean.NonVacuity.TotalChecked)
}

func TestRefutePredictiveSeparatingTrace(t *testing.T) {
	t.Run("ForkSystem_OneStepInsufficient", func(t *testing.T) {
		corpusDir := filepath.Join(t.TempDir(), "corpus_fork")
		fork := challenge.ForkSystem()
		out, err := expft.RefutePredictive("TestRefutePredictiveSeparatingTrace/ForkSystem", 3003, fork, 0, 1, 8, 512, corpusDir)
		if err != nil {
			t.Fatalf("RefutePredictive(fork): %v", err)
		}
		if !out.Found {
			t.Fatal("expected distinguishing trace for ForkSystem states (0, 1)")
		}
		if len(out.ReducedTape) >= len(out.OriginalTape) {
			t.Fatalf("expected tape shrink: orig=%d reduced=%d", len(out.OriginalTape), len(out.ReducedTape))
		}
		if len(out.ReducedInput) != 2 {
			t.Fatalf("expected minimal 2-step distinguishing trace for ForkSystem, got len=%d (%v)", len(out.ReducedInput), out.ReducedInput)
		}
		// Independent mass replay check.
		m0, err := fork.Mass(0, out.ReducedInput)
		if err != nil {
			t.Fatalf("fork.Mass(0): %v", err)
		}
		m1, err := fork.Mass(1, out.ReducedInput)
		if err != nil {
			t.Fatalf("fork.Mass(1): %v", err)
		}
		if m0 == m1 {
			t.Fatalf("independent mass replay did not separate states 0 and 1 on %v: m0=%d m1=%d", out.ReducedInput, m0, m1)
		}
		verifyRefutationArtifacts(t, out.OriginalTape, out.ReducedTape, out.OriginalCorpus, out.ReducedCorpus, out.ReplayToken, out.TapeLink, out.Trace)

		t.Logf("fork separating trace shrink: tape %d -> %d bytes, trace len %d (%v) -> %d (%v), mass(0)=%d != mass(1)=%d",
			len(out.OriginalTape), len(out.ReducedTape), len(out.OriginalInput), out.OriginalInput, len(out.ReducedInput), out.ReducedInput, m0, m1)
	})

	t.Run("HiddenSystem_ZeroWeightAndBisimilarControl", func(t *testing.T) {
		corpusDir := filepath.Join(t.TempDir(), "corpus_hidden")
		hidden := challenge.HiddenSystem()

		// States next(0, true)=0 and next(1, true)=2 are non-equivalent despite weight(0, true)==0.
		out, err := expft.RefutePredictive("TestRefutePredictiveSeparatingTrace/HiddenDiverging", 3004, hidden, 0, 2, 8, 512, corpusDir)
		if err != nil {
			t.Fatalf("RefutePredictive(hidden 0 vs 2): %v", err)
		}
		if !out.Found {
			t.Fatal("expected distinguishing trace for HiddenSystem post-zero-weight states (0, 2)")
		}
		if len(out.ReducedInput) != 1 {
			t.Fatalf("expected minimal 1-step distinguishing trace for HiddenSystem (0, 2), got %v", out.ReducedInput)
		}
		verifyRefutationArtifacts(t, out.OriginalTape, out.ReducedTape, out.OriginalCorpus, out.ReducedCorpus, out.ReplayToken, out.TapeLink, out.Trace)

		// Paired bisimilar/equivalent control: HiddenSystem states (0, 1) must have 0 falsifications.
		clean, err := expft.RefutePredictive("TestRefutePredictiveSeparatingTrace/HiddenControl", 3004, hidden, 0, 1, 8, 512, "")
		if err != nil {
			t.Fatalf("RefutePredictive(hidden control 0 vs 1): %v", err)
		}
		if clean.Found {
			t.Fatalf("false alarm on predictively equivalent HiddenSystem states (0, 1): %+v", clean.ReducedResult)
		}
		exact := challenge.CheckPredictiveEquivalence(hidden, 0, 1, nil)
		if exact.Status != challenge.StatusPassed {
			t.Fatalf("exact predictive equivalence check failed on HiddenSystem (0, 1): %+v", exact)
		}

		t.Logf("hidden zero-weight (0 vs 2) shrink: tape %d -> %d bytes, trace len %d -> %d (%v); equivalent control (0 vs 1): 0 falsifications across 512 traces",
			len(out.OriginalTape), len(out.ReducedTape), len(out.OriginalInput), len(out.ReducedInput), out.ReducedInput)
	})
}

func TestRefuteEqualityTableMutation(t *testing.T) {
	corpusDir := filepath.Join(t.TempDir(), "corpus_equality")
	lhsPath := []string{"support", "decode", "first"}
	rhsPath := []string{"root"}

	// Paired clean control: unmodified BinaryDiagramTables holds on all 27 elements.
	cleanRes := challenge.CheckEqualityLaw(challenge.BinaryDiagramTables(), lhsPath, rhsPath)
	if cleanRes.Status != challenge.StatusPassed {
		t.Fatalf("clean BinaryDiagramTables control failed: %+v", cleanRes)
	}
	if cleanRes.NonVacuity == nil || cleanRes.NonVacuity.SatisfyingCount != 27 {
		t.Fatalf("expected 27 checked elements on clean BinaryDiagramTables, got %+v", cleanRes.NonVacuity)
	}

	// Mutated table detection + shrinking + replay via fuzztape.
	out, err := expft.RefuteEqualityTable("TestRefuteEqualityTableMutation", 4004, 512, corpusDir)
	if err != nil {
		t.Fatalf("RefuteEqualityTable: %v", err)
	}
	if !out.Found {
		t.Fatal("expected fuzztape to find a violating BinaryDiagramTables mutation")
	}
	if len(out.ReducedTape) >= len(out.OriginalTape) {
		t.Fatalf("expected tape shrink: orig=%d reduced=%d", len(out.OriginalTape), len(out.ReducedTape))
	}
	verifyRefutationArtifacts(t, out.OriginalTape, out.ReducedTape, out.OriginalCorpus, out.ReducedCorpus, out.ReplayToken, out.TapeLink, out.Trace)

	t.Logf("equality table mutation shrink: tape %d -> %d bytes, mutation %s[%d]=%d -> %s[%d]=%d; clean control passed on 27/27 elements",
		len(out.OriginalTape), len(out.ReducedTape),
		out.OriginalInput.Table, out.OriginalInput.Index, out.OriginalInput.Value,
		out.ReducedInput.Table, out.ReducedInput.Index, out.ReducedInput.Value)
}

func verifyRefutationArtifacts(
	t *testing.T,
	origTape, redTape []byte,
	origCorpus, redCorpus, replayToken string,
	link *challenge.TapeLink,
	art expft.TraceArtifact,
) {
	t.Helper()
	if link == nil {
		t.Fatal("nil TapeLink")
	}
	if link.OriginalLen != len(origTape) || link.ReducedLen != len(redTape) {
		t.Fatalf("TapeLink lengths mismatch: %+v", link)
	}
	if link.OriginalSHA256 != expft.TapeSHA256(origTape) || link.ReducedSHA256 != expft.TapeSHA256(redTape) {
		t.Fatalf("TapeLink SHA256 mismatch: %+v", link)
	}
	if link.ReplayToken != replayToken || replayToken == "" {
		t.Fatalf("TapeLink ReplayToken mismatch: %q vs %q", link.ReplayToken, replayToken)
	}
	if _, decData, err := ft.DecodeReplayToken(replayToken); err != nil || !slices.Equal(decData, redTape) {
		t.Fatalf("DecodeReplayToken mismatch: err=%v match=%t", err, slices.Equal(decData, redTape))
	}
	if origCorpus != "" {
		b, err := ftcorpus.ReadFile(origCorpus)
		if err != nil || !slices.Equal(b, origTape) {
			t.Fatalf("corpus.ReadFile(orig) failed: err=%v match=%t", err, slices.Equal(b, origTape))
		}
	}
	if redCorpus != "" {
		b, err := ftcorpus.ReadFile(redCorpus)
		if err != nil || !slices.Equal(b, redTape) {
			t.Fatalf("corpus.ReadFile(reduced) failed: err=%v match=%t", err, slices.Equal(b, redTape))
		}
	}

	artPath := filepath.Join(t.TempDir(), "trace_link.json")
	if err := expft.WriteTraceArtifact(artPath, art); err != nil {
		t.Fatalf("WriteTraceArtifact: %v", err)
	}
	got, err := expft.ReadTraceArtifact(artPath)
	if err != nil {
		t.Fatalf("ReadTraceArtifact: %v", err)
	}
	if got.Schema != expft.ProofTraceSchema || got.FuzztapeRef == nil || got.FuzztapeRef.ReplayToken != replayToken || got.FuzztapeRef.SHA256 != link.ReducedSHA256 {
		t.Fatalf("TraceArtifact round-trip mismatch: %+v", got)
	}
}

func TestTraceArtifactSchema(t *testing.T) {
	art := expft.BuildTraceArtifact("case", "True", nil, nil, &challenge.Result{})
	if art.Schema == prooftrace.Schema || art.Schema != "golean.fuzztape/v1" {
		t.Fatalf("challenge artifact has schema %q", art.Schema)
	}
}
