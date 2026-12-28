package proofbench

import (
	"context"
	"fmt"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

// Suite schema and version constants.
const (
	// Schema identifies the wire format version of proofbench suites and reports.
	Schema = "golean.proofbench/v1"

	// SuiteVersion identifies the benchmark obligation set revision.
	SuiteVersion = "v1.0.0"

	// TargetObligations is the fixed 100-obligation roadmap denominator.
	TargetObligations = 100
)

// Obligation family names.
const (
	FamilyAlgebraicStructural = "algebraic_structural"
	FamilyProjectLemmas       = "project_lemmas"
	FamilyProgramCorrectness  = "program_correctness"
	FamilyUpgradeRepairs      = "upgrade_repairs"
	FamilySynthesis           = "synthesis"
	FamilyNegativeControls    = "negative_controls"
)

// Split values separate training and held-out obligation families.
const (
	SplitTrain   = "train"
	SplitHeldout = "heldout"
)

// Status values distinguish live executed obligations from honest HOLD slots.
const (
	StatusActive = "active"
	StatusHold   = "hold"
)

// ExpectedControlOutcome values classify required outcomes for negative controls.
const (
	ControlRefuted        = "refuted"
	ControlRejectedSorry  = "rejected_sorry"
	ControlRejectedPolicy = "rejected_policy"
	ControlRejectedStale  = "rejected_stale"
)

// DefaultFamilyQuotas returns the roadmap family quotas summing to 100.
func DefaultFamilyQuotas() map[string]int {
	return map[string]int{
		FamilyAlgebraicStructural: 25,
		FamilyProjectLemmas:       20,
		FamilyProgramCorrectness:  20,
		FamilyUpgradeRepairs:      15,
		FamilySynthesis:           10,
		FamilyNegativeControls:    10,
	}
}

// SourcePin records an immutable read-only source repository revision that
// grounds obligations in a benchmark suite.
type SourcePin struct {
	Repo     string `json:"repo"`
	Revision string `json:"revision"`
	Path     string `json:"path"`
	Note     string `json:"note,omitempty"`
}

// DefaultSources returns the pinned read-only fixture sources for DefaultSuite.
func DefaultSources() []SourcePin {
	return []SourcePin{
		{
			Repo:     "github.com/tmc/golean",
			Revision: "293e52a",
			Path:     "exp/{proofstate,search,prooftrace,challenge,synthesis}",
			Note:     "GoLean core proofstate, search, challenge, and kernel checker primitives",
		},
		{
			Repo:     "github.com/tmc/ct",
			Revision: "d9693e3f",
			Path:     "exp/lemmas/{Base,Found}.lean; exp/predictive/Predictive.lean",
			Note:     "Width-2/width-3 cancellation laws and predictive equivalence fixtures",
		},
		{
			Repo:     "github.com/tmc/pbe",
			Revision: "17dd2e81",
			Path:     "exp/equality/cmd/binary/testdata/binary.json; examples/proofworkflow/workflow.go",
			Note:     "Binary diagram equality replay and guarded bitvec midpoint/alignUp workflows",
		},
		{
			Repo:     "github.com/tmc/fuzztape",
			Revision: "409c1cbb",
			Path:     "tape; machine; corpus",
			Note:     "Stateful shrinking and replay-token regression corpus harness",
		},
	}
}

// Obligation describes one slot in a versioned proofbench suite.
type Obligation struct {
	ID                     string   `json:"id"`
	Family                 string   `json:"family"`
	Subfamily              string   `json:"subfamily"`
	Split                  string   `json:"split"`
	Status                 string   `json:"status"`
	HoldReason             string   `json:"holdReason,omitempty"`
	SourceRef              string   `json:"sourceRef,omitempty"`
	Module                 string   `json:"module,omitempty"`
	Header                 string   `json:"header,omitempty"`
	Statement              string   `json:"statement,omitempty"`
	CandidateTactics       []string `json:"candidateTactics,omitempty"`
	ReferenceScript        []string `json:"referenceScript,omitempty"`
	AllowedAxioms          []string `json:"allowedAxioms,omitempty"`
	IsNegativeControl      bool     `json:"isNegativeControl,omitempty"`
	ExpectedControlOutcome string   `json:"expectedControlOutcome,omitempty"`
	TargetDecl             string   `json:"targetDecl,omitempty"`
}

// CoverageSummary reports active vs. hold counts against the 100-obligation target.
type CoverageSummary struct {
	Target                int            `json:"target"`
	Active                int            `json:"active"`
	Hold                  int            `json:"hold"`
	TrainActive           int            `json:"trainActive"`
	HeldoutActive         int            `json:"heldoutActive"`
	NegativeControlActive int            `json:"negativeControlActive"`
	ActiveByFamily        map[string]int `json:"activeByFamily"`
	HoldByFamily          map[string]int `json:"holdByFamily"`
}

// Suite is a versioned 100-obligation benchmark suite.
type Suite struct {
	Schema       string         `json:"schema"`
	Version      string         `json:"version"`
	TargetCount  int            `json:"targetCount"`
	FamilyQuotas map[string]int `json:"familyQuotas"`
	Sources      []SourcePin    `json:"sources"`
	Obligations  []Obligation   `json:"obligations"`
}

// Coverage computes active, hold, split, and per-family coverage counts for s.
func (s Suite) Coverage() CoverageSummary {
	cov := CoverageSummary{
		Target:         s.TargetCount,
		ActiveByFamily: make(map[string]int),
		HoldByFamily:   make(map[string]int),
	}
	if cov.Target == 0 {
		cov.Target = TargetObligations
	}
	for fam := range s.FamilyQuotas {
		cov.ActiveByFamily[fam] = 0
		cov.HoldByFamily[fam] = 0
	}
	for _, ob := range s.Obligations {
		switch ob.Status {
		case StatusActive:
			cov.Active++
			cov.ActiveByFamily[ob.Family]++
			switch ob.Split {
			case SplitTrain:
				cov.TrainActive++
			case SplitHeldout:
				cov.HeldoutActive++
			}
			if ob.IsNegativeControl {
				cov.NegativeControlActive++
			}
		case StatusHold:
			cov.Hold++
			cov.HoldByFamily[ob.Family]++
		}
	}
	return cov
}

// ActiveObligations returns a defensive copy of all active obligations in s.
func (s Suite) ActiveObligations() []Obligation {
	out := make([]Obligation, 0, len(s.Obligations))
	for _, ob := range s.Obligations {
		if ob.Status == StatusActive {
			out = append(out, cloneObligation(ob))
		}
	}
	return out
}

func cloneObligation(ob Obligation) Obligation {
	ob.CandidateTactics = slices.Clone(ob.CandidateTactics)
	ob.ReferenceScript = slices.Clone(ob.ReferenceScript)
	ob.AllowedAxioms = slices.Clone(ob.AllowedAxioms)
	return ob
}

// Validate enforces all suite integrity and honest-coverage invariants:
//   - Schema is "golean.proofbench/v1" and TargetCount is 100.
//   - Exactly 100 distinct non-empty obligation IDs exist with zero duplicates.
//   - FamilyQuotas sum to 100 and match actual counts per family.
//   - Every active obligation has non-empty Statement and SourceRef.
//   - Every hold obligation has non-empty HoldReason.
//   - Every active negative control has a recognized ExpectedControlOutcome.
//   - Held-out subfamilies are strictly disjoint from train subfamilies.
//   - Every SourcePin names Repo, Revision, and Path.
func (s Suite) Validate() error {
	if s.Schema != Schema {
		return fmt.Errorf("invalid suite schema %q, want %q", s.Schema, Schema)
	}
	if strings.TrimSpace(s.Version) == "" {
		return fmt.Errorf("missing suite version")
	}
	if s.TargetCount != TargetObligations {
		return fmt.Errorf("target count %d != %d", s.TargetCount, TargetObligations)
	}
	if len(s.Sources) == 0 {
		return fmt.Errorf("suite must declare at least one source pin")
	}
	for i, src := range s.Sources {
		if strings.TrimSpace(src.Repo) == "" || strings.TrimSpace(src.Revision) == "" || strings.TrimSpace(src.Path) == "" {
			return fmt.Errorf("source pin %d missing repo, revision, or path", i)
		}
	}

	quotaSum := 0
	for fam, q := range s.FamilyQuotas {
		if strings.TrimSpace(fam) == "" {
			return fmt.Errorf("empty family name in familyQuotas")
		}
		if q < 0 {
			return fmt.Errorf("negative quota %d for family %q", q, fam)
		}
		quotaSum += q
	}
	if quotaSum != TargetObligations {
		return fmt.Errorf("family quotas sum to %d, want %d", quotaSum, TargetObligations)
	}
	if len(s.Obligations) != TargetObligations {
		return fmt.Errorf("obligation count %d != %d", len(s.Obligations), TargetObligations)
	}

	seenIDs := make(map[string]bool, len(s.Obligations))
	familyCounts := make(map[string]int, len(s.FamilyQuotas))
	trainSubfamilies := make(map[string]string)
	heldoutSubfamilies := make(map[string]string)

	for i, ob := range s.Obligations {
		if strings.TrimSpace(ob.ID) == "" {
			return fmt.Errorf("obligation %d has empty ID", i)
		}
		if seenIDs[ob.ID] {
			return fmt.Errorf("duplicate obligation ID %q", ob.ID)
		}
		seenIDs[ob.ID] = true

		if _, ok := s.FamilyQuotas[ob.Family]; !ok {
			return fmt.Errorf("obligation %q has unknown family %q", ob.ID, ob.Family)
		}
		familyCounts[ob.Family]++

		if strings.TrimSpace(ob.Subfamily) == "" {
			return fmt.Errorf("obligation %q has empty subfamily", ob.ID)
		}

		switch ob.Split {
		case SplitTrain:
			trainSubfamilies[ob.Subfamily] = ob.ID
		case SplitHeldout:
			heldoutSubfamilies[ob.Subfamily] = ob.ID
		default:
			return fmt.Errorf("obligation %q has invalid split %q", ob.ID, ob.Split)
		}

		switch ob.Status {
		case StatusActive:
			if strings.TrimSpace(ob.Statement) == "" {
				return fmt.Errorf("active obligation %q has empty statement", ob.ID)
			}
			if strings.TrimSpace(ob.SourceRef) == "" {
				return fmt.Errorf("active obligation %q has empty sourceRef", ob.ID)
			}
			if ob.IsNegativeControl {
				if !validControlOutcome(ob.ExpectedControlOutcome) {
					return fmt.Errorf("active negative control %q has invalid expectedControlOutcome %q", ob.ID, ob.ExpectedControlOutcome)
				}
			} else if ob.ExpectedControlOutcome != "" {
				return fmt.Errorf("positive obligation %q must not set expectedControlOutcome %q", ob.ID, ob.ExpectedControlOutcome)
			}
		case StatusHold:
			if strings.TrimSpace(ob.HoldReason) == "" {
				return fmt.Errorf("hold obligation %q has empty holdReason", ob.ID)
			}
		default:
			return fmt.Errorf("obligation %q has invalid status %q", ob.ID, ob.Status)
		}
	}

	for fam, want := range s.FamilyQuotas {
		if got := familyCounts[fam]; got != want {
			return fmt.Errorf("family %q has %d obligations, quota requires %d", fam, got, want)
		}
	}

	for sub, heldID := range heldoutSubfamilies {
		if trainID, overlap := trainSubfamilies[sub]; overlap {
			return fmt.Errorf("heldout subfamily %q (%s) overlaps train subfamily (%s)", sub, heldID, trainID)
		}
	}
	return nil
}

func validControlOutcome(v string) bool {
	switch v {
	case ControlRefuted, ControlRejectedSorry, ControlRejectedPolicy, ControlRejectedStale:
		return true
	default:
		return false
	}
}

// DefaultSuite returns the canonical 100-obligation GoLean benchmark suite:
// 22 genuinely executed active obligations (12 train, 10 heldout; 16 positive
// and 6 negative controls) grounded in read-only fixture revisions, plus 78
// explicit HOLD slots with honest HoldReason descriptions.
func DefaultSuite() Suite {
	quotas := DefaultFamilyQuotas()
	obs := make([]Obligation, 0, TargetObligations)

	// 1. algebraic_structural (25 slots: 8 active [4 train width-2, 4 heldout width-3], 17 hold).
	obs = append(obs, activeCancellationObligations()...)
	obs = append(obs, holdSlots(
		FamilyAlgebraicStructural,
		"alg-hold",
		"algebraic_hold_pending",
		SplitHeldout,
		quotas[FamilyAlgebraicStructural]-8,
		"pending categorical/groupoid/Mathlib algebraic snapshot extraction",
	)...)

	// 2. project_lemmas (20 slots: 3 active [2 train, 1 heldout], 17 hold).
	obs = append(obs, activeProjectLemmaObligations()...)
	obs = append(obs, holdSlots(
		FamilyProjectLemmas,
		"proj-hold",
		"project_hold_pending",
		SplitHeldout,
		quotas[FamilyProjectLemmas]-3,
		"pending SC/VRF/MLS/specbind/Engo snapshot extraction",
	)...)

	// 3. program_correctness (20 slots: 3 active [2 train, 1 heldout], 17 hold).
	obs = append(obs, activeProgramCorrectnessObligations()...)
	obs = append(obs, holdSlots(
		FamilyProgramCorrectness,
		"prog-hold",
		"program_hold_pending",
		SplitHeldout,
		quotas[FamilyProgramCorrectness]-3,
		"pending runtime/bitvec/Engo program-correctness snapshot extraction",
	)...)

	// 4. upgrade_repairs (15 slots: 0 active, 15 hold).
	obs = append(obs, holdSlots(
		FamilyUpgradeRepairs,
		"upg-hold",
		"upgrade_hold_pending",
		SplitHeldout,
		quotas[FamilyUpgradeRepairs],
		"pending multi-version upgrade repair corpus",
	)...)

	// 5. synthesis (10 slots: 2 active [1 train, 1 heldout], 8 hold).
	obs = append(obs, activeSynthesisObligations()...)
	obs = append(obs, holdSlots(
		FamilySynthesis,
		"synth-hold",
		"synthesis_hold_pending",
		SplitHeldout,
		quotas[FamilySynthesis]-2,
		"pending e-graph/PBE synthesis corpus extraction across domains",
	)...)

	// 6. negative_controls (10 slots: 6 active [3 train, 3 heldout], 4 hold).
	obs = append(obs, activeNegativeControlObligations()...)
	obs = append(obs, holdSlots(
		FamilyNegativeControls,
		"neg-hold",
		"negctrl_hold_pending",
		SplitHeldout,
		quotas[FamilyNegativeControls]-6,
		"pending multi-repo regression and mutation negative controls",
	)...)

	return Suite{
		Schema:       Schema,
		Version:      SuiteVersion,
		TargetCount:  TargetObligations,
		FamilyQuotas: maps.Clone(quotas),
		Sources:      DefaultSources(),
		Obligations:  obs,
	}
}

func holdSlots(family, idPrefix, subfamily, split string, count int, reason string) []Obligation {
	out := make([]Obligation, 0, count)
	for i := 1; i <= count; i++ {
		out = append(out, Obligation{
			ID:                fmt.Sprintf("%s-%02d", idPrefix, i),
			Family:            family,
			Subfamily:         subfamily,
			Split:             split,
			Status:            StatusHold,
			HoldReason:        reason,
			IsNegativeControl: family == FamilyNegativeControls,
		})
	}
	return out
}

func activeCancellationObligations() []Obligation {
	const header = "open BenchBase.Cancellation"
	const w2Prefix = `∀ {C : Type} {H : C → C → Type} (comp : {a b c : C} → H a b → H b c → H a c) ` +
		`(assoc : ∀ {a b c d : C} (f : H a b) (g : H b c) (h : H c d), comp (comp f g) h = comp f (comp g h)) ` +
		`{X Y Z : C} (f : H X Y) (g : H Y Z), `
	const w3Prefix = `∀ {C : Type} {H : C → C → Type} (comp : {a b c : C} → H a b → H b c → H a c) ` +
		`(assoc : ∀ {a b c d : C} (f : H a b) (g : H b c) (h : H c d), comp (comp f g) h = comp f (comp g h)) ` +
		`{X Y Z T : C} (f : H X Y) (g : H Y Z) (h : H Z T), `

	proofFound0 := strings.Join([]string{
		"intro C H comp assoc X Y Z f g p0 W u v e0",
		"have e1 : comp u (comp f g) = comp v (comp f g) := by simpa only [assoc] using congrArg (fun z => comp z g) e0",
		"apply p0",
		"simpa only [assoc] using e1",
	}, "\n")
	proofFound1 := strings.Join([]string{
		"intro C H comp assoc X Y Z f g p0 p1 W u v e0",
		"have e1 : comp u f = comp v f := by apply p1; simpa only [assoc] using e0",
		"apply p0",
		"simpa only [assoc] using e1",
	}, "\n")
	proofFound2 := strings.Join([]string{
		"intro C H comp assoc X Y Z f g p0 W u v e0",
		"have e1 : comp (comp f g) u = comp (comp f g) v := by simpa only [assoc] using congrArg (fun z => comp f z) e0",
		"apply p0",
		"simpa only [assoc] using e1",
	}, "\n")
	proofFound3 := strings.Join([]string{
		"intro C H comp assoc X Y Z f g p0 p1 W u v e0",
		"have e1 : comp g u = comp g v := by apply p0; simpa only [assoc] using e0",
		"apply p1",
		"simpa only [assoc] using e1",
	}, "\n")

	proofFound4 := strings.Join([]string{
		"intro C H comp assoc X Y Z T f g h p0 W u v e0",
		"have e1 : comp u (comp f g) = comp v (comp f g) := by simpa only [assoc] using congrArg (fun z => comp z g) e0",
		"have e2 : comp u (comp (comp f g) h) = comp v (comp (comp f g) h) := by simpa only [assoc] using congrArg (fun z => comp z h) e1",
		"apply p0",
		"simpa only [assoc] using e2",
	}, "\n")
	proofFound5 := strings.Join([]string{
		"intro C H comp assoc X Y Z T f g h p0 p1 W u v e0",
		"have e1 : comp u (comp (comp f g) h) = comp v (comp (comp f g) h) := by simpa only [assoc] using congrArg (fun z => comp z h) e0",
		"have e2 : comp u f = comp v f := by apply p1; simpa only [assoc] using e1",
		"apply p0",
		"simpa only [assoc] using e2",
	}, "\n")
	proofFound6 := strings.Join([]string{
		"intro C H comp assoc X Y Z T f g h p0 W u v e0",
		"have e1 : comp u (comp (comp f g) h) = comp v (comp (comp f g) h) := by simpa only [assoc] using congrArg (fun z => comp z h) e0",
		"apply p0",
		"simpa only [assoc] using e1",
	}, "\n")
	proofFound7 := strings.Join([]string{
		"intro C H comp assoc X Y Z T f g h p0 p1 p2 W u v e0",
		"have e1 : comp u (comp f g) = comp v (comp f g) := by apply p2; simpa only [assoc] using e0",
		"have e2 : comp u f = comp v f := by apply p1; simpa only [assoc] using e1",
		"apply p0",
		"simpa only [assoc] using e2",
	}, "\n")

	return []Obligation{
		{
			ID:               "alg-cancel-w2-01",
			Family:           FamilyAlgebraicStructural,
			Subfamily:        "cancellation_width2",
			Split:            SplitTrain,
			Status:           StatusActive,
			SourceRef:        "ct@d9693e3f:exp/lemmas/Found.lean#found0",
			Module:           "BenchBase",
			Header:           header,
			Statement:        w2Prefix + "mono (H := H) (@comp) (comp f g) → mono (H := H) (@comp) f",
			CandidateTactics: []string{"rfl", "simp", proofFound0},
			ReferenceScript:  []string{proofFound0},
		},
		{
			ID:               "alg-cancel-w2-02",
			Family:           FamilyAlgebraicStructural,
			Subfamily:        "cancellation_width2",
			Split:            SplitTrain,
			Status:           StatusActive,
			SourceRef:        "ct@d9693e3f:exp/lemmas/Found.lean#found1",
			Module:           "BenchBase",
			Header:           header,
			Statement:        w2Prefix + "mono (H := H) (@comp) f → mono (H := H) (@comp) g → mono (H := H) (@comp) (comp f g)",
			CandidateTactics: []string{"rfl", "simp", proofFound1},
			ReferenceScript:  []string{proofFound1},
		},
		{
			ID:               "alg-cancel-w2-03",
			Family:           FamilyAlgebraicStructural,
			Subfamily:        "cancellation_width2",
			Split:            SplitTrain,
			Status:           StatusActive,
			SourceRef:        "ct@d9693e3f:exp/lemmas/Found.lean#found2",
			Module:           "BenchBase",
			Header:           header,
			Statement:        w2Prefix + "epi (H := H) (@comp) (comp f g) → epi (H := H) (@comp) g",
			CandidateTactics: []string{"rfl", "simp", proofFound2},
			ReferenceScript:  []string{proofFound2},
		},
		{
			ID:               "alg-cancel-w2-04",
			Family:           FamilyAlgebraicStructural,
			Subfamily:        "cancellation_width2",
			Split:            SplitTrain,
			Status:           StatusActive,
			SourceRef:        "ct@d9693e3f:exp/lemmas/Found.lean#found3",
			Module:           "BenchBase",
			Header:           header,
			Statement:        w2Prefix + "epi (H := H) (@comp) f → epi (H := H) (@comp) g → epi (H := H) (@comp) (comp f g)",
			CandidateTactics: []string{"rfl", "simp", proofFound3},
			ReferenceScript:  []string{proofFound3},
		},
		{
			ID:               "alg-cancel-w3-01",
			Family:           FamilyAlgebraicStructural,
			Subfamily:        "cancellation_width3",
			Split:            SplitHeldout,
			Status:           StatusActive,
			SourceRef:        "ct@d9693e3f:exp/lemmas/Found.lean#found4",
			Module:           "BenchBase",
			Header:           header,
			Statement:        w3Prefix + "mono (H := H) (@comp) (comp (comp f g) h) → mono (H := H) (@comp) f",
			CandidateTactics: []string{"rfl", "simp", proofFound4},
			ReferenceScript:  []string{proofFound4},
		},
		{
			ID:               "alg-cancel-w3-02",
			Family:           FamilyAlgebraicStructural,
			Subfamily:        "cancellation_width3",
			Split:            SplitHeldout,
			Status:           StatusActive,
			SourceRef:        "ct@d9693e3f:exp/lemmas/Found.lean#found5",
			Module:           "BenchBase",
			Header:           header,
			Statement:        w3Prefix + "mono (H := H) (@comp) f → mono (H := H) (@comp) (comp g h) → mono (H := H) (@comp) (comp f g)",
			CandidateTactics: []string{"rfl", "simp", proofFound5},
			ReferenceScript:  []string{proofFound5},
		},
		{
			ID:               "alg-cancel-w3-03",
			Family:           FamilyAlgebraicStructural,
			Subfamily:        "cancellation_width3",
			Split:            SplitHeldout,
			Status:           StatusActive,
			SourceRef:        "ct@d9693e3f:exp/lemmas/Found.lean#found6",
			Module:           "BenchBase",
			Header:           header,
			Statement:        w3Prefix + "mono (H := H) (@comp) (comp (comp f g) h) → mono (H := H) (@comp) (comp f g)",
			CandidateTactics: []string{"rfl", "simp", proofFound6},
			ReferenceScript:  []string{proofFound6},
		},
		{
			ID:               "alg-cancel-w3-04",
			Family:           FamilyAlgebraicStructural,
			Subfamily:        "cancellation_width3",
			Split:            SplitHeldout,
			Status:           StatusActive,
			SourceRef:        "ct@d9693e3f:exp/lemmas/Found.lean#found7",
			Module:           "BenchBase",
			Header:           header,
			Statement:        w3Prefix + "mono (H := H) (@comp) f → mono (H := H) (@comp) g → mono (H := H) (@comp) h → mono (H := H) (@comp) (comp (comp f g) h)",
			CandidateTactics: []string{"rfl", "simp", proofFound7},
			ReferenceScript:  []string{proofFound7},
		},
	}
}

func activeProjectLemmaObligations() []Obligation {
	const header = "open BenchBase.Predictive"
	proofZeroWeight := strings.Join([]string{
		"refine ⟨?_, rfl, fun h => ?_⟩",
		"· intro w",
		"  induction w with",
		"  | nil => rfl",
		"  | cons a w ih =>",
		"    cases a with",
		"    | false => exact congrArg (fun n => 1 * n) ih",
		"    | true => simp [Machine.mass, hidden, fork]",
		"· have bad := hidden.weight_eq h true",
		"  exact (by decide : hidden.weight (hidden.next 0 true) true ≠ hidden.weight (hidden.next 1 true) true) bad",
	}, "\n")
	proofStable := "intro S A M s t h a; exact ⟨M.weight_eq h a, M.successor h a⟩"

	return []Obligation{
		{
			ID:               "proj-pred-01",
			Family:           FamilyProjectLemmas,
			Subfamily:        "predictive_equivalence",
			Split:            SplitTrain,
			Status:           StatusActive,
			SourceRef:        "ct@d9693e3f:exp/predictive/Predictive.lean#one_step_insufficient",
			Module:           "BenchBase",
			Header:           header,
			Statement:        "(∀ a, fork.weight 0 a = fork.weight 1 a) ∧ fork.mass 0 [false, false] ≠ fork.mass 1 [false, false]",
			CandidateTactics: []string{"rfl", "omega", "decide"},
			ReferenceScript:  []string{"decide"},
		},
		{
			ID:               "proj-pred-02",
			Family:           FamilyProjectLemmas,
			Subfamily:        "predictive_equivalence",
			Split:            SplitTrain,
			Status:           StatusActive,
			SourceRef:        "ct@d9693e3f:exp/predictive/Predictive.lean#zero_weight",
			Module:           "BenchBase",
			Header:           header,
			Statement:        "hidden.same 0 1 ∧ hidden.weight 0 true = 0 ∧ ¬ hidden.same (hidden.next 0 true) (hidden.next 1 true)",
			CandidateTactics: []string{"rfl", "simp", proofZeroWeight},
			ReferenceScript:  []string{proofZeroWeight},
		},
		{
			ID:               "proj-pred-03",
			Family:           FamilyProjectLemmas,
			Subfamily:        "predictive_quotient",
			Split:            SplitHeldout,
			Status:           StatusActive,
			SourceRef:        "ct@d9693e3f:exp/predictive/Predictive.lean#predictive_stable",
			Module:           "BenchBase",
			Header:           header,
			Statement:        "∀ {S A : Type} (M : Machine S A), M.stable M.predictive",
			CandidateTactics: []string{"rfl", "simp", proofStable},
			ReferenceScript:  []string{proofStable},
		},
	}
}

func activeProgramCorrectnessObligations() []Obligation {
	proofBV32Midpoint := strings.Join([]string{
		"intro a b h",
		"rw [BitVec.toNat_udiv, BitVec.toNat_add, BitVec.toNat_ofNat]",
		"rw [Nat.mod_eq_of_lt h]",
	}, "\n")

	return []Obligation{
		{
			ID:               "prog-nat-01",
			Family:           FamilyProgramCorrectness,
			Subfamily:        "nat_bool_structural",
			Split:            SplitTrain,
			Status:           StatusActive,
			SourceRef:        "golean@293e52a:exp/proofstate/proofstate_test.go#nat_add_comm_zero",
			Module:           "BenchBase",
			Statement:        "∀ (a b : Nat), a + b = b + a ∧ a + 0 = a",
			CandidateTactics: []string{"rfl", "intro a b; exact ⟨Nat.add_comm a b, Nat.add_zero a⟩", "intro a b; omega"},
			ReferenceScript:  []string{"intro a b; exact ⟨Nat.add_comm a b, Nat.add_zero a⟩"},
		},
		{
			ID:               "prog-bool-01",
			Family:           FamilyProgramCorrectness,
			Subfamily:        "nat_bool_structural",
			Split:            SplitTrain,
			Status:           StatusActive,
			SourceRef:        "golean@293e52a:exp/proofbench/suite.go#bool_demorgan",
			Module:           "BenchBase",
			Statement:        "∀ (a b : Bool), (!(a && b)) = ((!a) || (!b))",
			CandidateTactics: []string{"rfl", "intro a b; cases a <;> cases b <;> rfl"},
			ReferenceScript:  []string{"intro a b; cases a <;> cases b <;> rfl"},
			TargetDecl:       "BenchBase.helper_bool_not_and",
		},
		{
			ID:               "prog-bv-01",
			Family:           FamilyProgramCorrectness,
			Subfamily:        "bitvec_guarded",
			Split:            SplitHeldout,
			Status:           StatusActive,
			SourceRef:        "pbe@17dd2e81:examples/proofworkflow/workflow.go#midpoint_guarded",
			Module:           "BenchBase",
			Statement:        "∀ (a b : BitVec 32), a.toNat + b.toNat < 2 ^ 32 → ((a + b) / 2#32).toNat = (a.toNat + b.toNat) / 2",
			CandidateTactics: []string{"rfl", "omega", proofBV32Midpoint},
			ReferenceScript:  []string{proofBV32Midpoint},
		},
	}
}

func activeSynthesisObligations() []Obligation {
	const binSig = "∀ (Tree Law Support Prediction : Type) " +
		"(joint : Tree → Law) (support : Tree → Support) (decode : Support → Law) " +
		"(first : Law → Prediction) (root : Tree → Prediction) " +
		"(h1 : ∀ x, decode (support x) = joint x) " +
		"(h2 : ∀ x, first (joint x) = root x) (x : Tree), "

	proofCalcFwd := strings.Join([]string{
		"intro Tree Law Support Prediction joint support decode first root h1 h2 x",
		"calc",
		"  first (decode (support x)) = first (joint x) := congrArg (fun z => first z) (h1 x)",
		"  _ = root x := h2 x",
	}, "\n")

	proofCalcSymm := strings.Join([]string{
		"intro Tree Law Support Prediction joint support decode first root h1 h2 x",
		"calc",
		"  root x = first (joint x) := Eq.symm (h2 x)",
		"  _ = first (decode (support x)) := congrArg (fun z => first z) (Eq.symm (h1 x))",
	}, "\n")

	return []Obligation{
		{
			ID:               "synth-eq-01",
			Family:           FamilySynthesis,
			Subfamily:        "equality_replay",
			Split:            SplitTrain,
			Status:           StatusActive,
			SourceRef:        "pbe@17dd2e81:exp/equality/cmd/binary/testdata/binary.json#replay_calc",
			Module:           "BenchBase",
			Statement:        binSig + "first (decode (support x)) = root x",
			CandidateTactics: []string{"rfl", "simp", proofCalcFwd},
			ReferenceScript:  []string{proofCalcFwd},
		},
		{
			ID:               "synth-eq-02",
			Family:           FamilySynthesis,
			Subfamily:        "equality_compose",
			Split:            SplitHeldout,
			Status:           StatusActive,
			SourceRef:        "pbe@17dd2e81:exp/equality/cmd/binary/testdata/binary.json#replay_symm_calc",
			Module:           "BenchBase",
			Statement:        binSig + "root x = first (decode (support x))",
			CandidateTactics: []string{"rfl", "simp", proofCalcSymm},
			ReferenceScript:  []string{proofCalcSymm},
		},
	}
}

func activeNegativeControlObligations() []Obligation {
	return []Obligation{
		{
			ID:                     "neg-ctrl-01",
			Family:                 FamilyNegativeControls,
			Subfamily:              "premise_deletion",
			Split:                  SplitTrain,
			Status:                 StatusActive,
			SourceRef:              "ct@d9693e3f:exp/lemmas/Found.lean#premise_deletion_left_cancel",
			Module:                 "BenchBase",
			Statement:              "∀ {A B C : Type} (f : B → C) (g : A → B), Function.Injective (f ∘ g) → Function.Injective f",
			CandidateTactics:       []string{"rfl", "intro A B C f g h; exact h", "simp"},
			IsNegativeControl:      true,
			ExpectedControlOutcome: ControlRefuted,
		},
		{
			ID:                     "neg-ctrl-02",
			Family:                 FamilyNegativeControls,
			Subfamily:              "sorry_injection",
			Split:                  SplitTrain,
			Status:                 StatusActive,
			SourceRef:              "golean@293e52a:exp/proofstate/verify.go#sorry_rejection",
			Module:                 "BenchBase",
			Statement:              "False",
			CandidateTactics:       []string{"rfl", "sorry"},
			IsNegativeControl:      true,
			ExpectedControlOutcome: ControlRejectedSorry,
		},
		{
			ID:                     "neg-ctrl-03",
			Family:                 FamilyNegativeControls,
			Subfamily:              "axiom_policy",
			Split:                  SplitTrain,
			Status:                 StatusActive,
			SourceRef:              "golean@293e52a:exp/internal/axioms/axioms.go#policy_rejection",
			Module:                 "BenchBase",
			Statement:              "∀ (a b : Nat), a + b = b + a",
			CandidateTactics:       []string{"exact BenchBase.tainted_ax"},
			IsNegativeControl:      true,
			ExpectedControlOutcome: ControlRejectedPolicy,
			TargetDecl:             "BenchBase.helper_nat_add_comm",
		},
		{
			ID:                     "neg-ctrl-04",
			Family:                 FamilyNegativeControls,
			Subfamily:              "mutated_explanation",
			Split:                  SplitHeldout,
			Status:                 StatusActive,
			SourceRef:              "pbe@17dd2e81:exp/equality/cmd/binary/testdata/binary.json#mutated_decode",
			Module:                 "BenchBase",
			Statement:              "∀ (x : Fin 27), BenchBase.binFirst (BenchBase.binDecodeMut (BenchBase.binSupport x.val)) = BenchBase.binRoot x.val",
			CandidateTactics:       []string{"decide", "intro x; rfl"},
			IsNegativeControl:      true,
			ExpectedControlOutcome: ControlRefuted,
		},
		{
			ID:                     "neg-ctrl-05",
			Family:                 FamilyNegativeControls,
			Subfamily:              "predictive_distinguishing",
			Split:                  SplitHeldout,
			Status:                 StatusActive,
			SourceRef:              "ct@d9693e3f:exp/predictive/Predictive.lean#fork_non_equivalent",
			Module:                 "BenchBase",
			Header:                 "open BenchBase.Predictive",
			Statement:              "fork.same 0 1",
			CandidateTactics:       []string{"intro w; rfl", "intro w; decide"},
			IsNegativeControl:      true,
			ExpectedControlOutcome: ControlRefuted,
		},
		{
			ID:                     "neg-ctrl-06",
			Family:                 FamilyNegativeControls,
			Subfamily:              "stale_build",
			Split:                  SplitHeldout,
			Status:                 StatusActive,
			SourceRef:              "golean@293e52a:exp/challenge/controls.go#stale_result",
			Module:                 "BenchBase",
			Statement:              "∀ (n : Nat), n = n",
			CandidateTactics:       []string{"intro n; rfl"},
			IsNegativeControl:      true,
			ExpectedControlOutcome: ControlRejectedStale,
		},
	}
}

// FixtureProject describes a built self-contained Lean 4 benchmark workspace
// created by [MaterializeFixtureProject].
type FixtureProject struct {
	Root      string
	Modules   []string
	Toolchain toolchain.Toolchain
}

// MaterializeFixtureProject writes and builds the self-contained Lean 4
// fixture project ("BenchBase") inside dir for the requested Lean release
// (defaulting to "v4.37.1"). Callers should pass a disposable directory such
// as t.TempDir().
func MaterializeFixtureProject(ctx context.Context, dir, release string) (FixtureProject, error) {
	if strings.TrimSpace(dir) == "" {
		return FixtureProject{}, fmt.Errorf("materialize fixture project: empty directory")
	}
	if strings.TrimSpace(release) == "" {
		release = "v4.37.1"
	}
	files := map[string]string{
		"lean-toolchain": "leanprover/lean4:" + release + "\n",
		"lakefile.toml":  "name = \"proofbench\"\n[[lean_lib]]\nname = \"BenchBase\"\n",
		"BenchBase.lean": benchBaseLeanSource,
	}
	for name, content := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(content), 0600); err != nil {
			return FixtureProject{}, fmt.Errorf("write fixture %s: %w", name, err)
		}
	}
	tc, err := toolchain.Subprocess(ctx, dir)
	if err != nil {
		return FixtureProject{}, fmt.Errorf("select Lean %s toolchain: %w", release, err)
	}
	if res, err := lake.Build(ctx, tc, dir, lake.BuildOptions{}, "BenchBase"); err != nil {
		return FixtureProject{}, fmt.Errorf("build BenchBase (%s): %w (%s)", release, err, strings.TrimSpace(res.Stderr))
	}
	return FixtureProject{
		Root:      dir,
		Modules:   []string{"BenchBase"},
		Toolchain: tc,
	}, nil
}

const benchBaseLeanSource = `namespace BenchBase

axiom tainted_ax : ∀ (a b : Nat), a + b = b + a

theorem helper_nat_add_comm (a b : Nat) : a + b = b + a := Nat.add_comm a b
theorem helper_nat_add_zero (a : Nat) : a + 0 = a := Nat.add_zero a
theorem helper_bool_not_and (a b : Bool) : (!(a && b)) = ((!a) || (!b)) := by
  cases a <;> cases b <;> rfl

theorem distractor_nat_refl (n : Nat) : n = n := rfl
theorem distractor_nat_le_refl (n : Nat) : n ≤ n := Nat.le_refl n
theorem distractor_bool_refl (b : Bool) : b = b := rfl
theorem distractor_true : True := trivial

namespace Cancellation

def mono {C : Type} {H : C → C → Type}
    (comp : {a b c : C} → H a b → H b c → H a c) {X Y : C} (f : H X Y) : Prop :=
  ∀ {W} (u v : H W X), comp u f = comp v f → u = v

def epi {C : Type} {H : C → C → Type}
    (comp : {a b c : C} → H a b → H b c → H a c) {X Y : C} (f : H X Y) : Prop :=
  ∀ {W} (u v : H Y W), comp f u = comp f v → u = v

end Cancellation

namespace Predictive

structure Machine (S A : Type) where
  weight : S → A → Nat
  next : S → A → S

namespace Machine
variable {S A : Type} (M : Machine S A)

def mass (s : S) : List A → Nat
  | [] => 1
  | a :: w => M.weight s a * mass (M.next s a) w

def same (s t : S) : Prop := ∀ w, M.mass s w = M.mass t w

theorem weight_eq {s t : S} (h : M.same s t) (a : A) :
    M.weight s a = M.weight t a := by
  simpa only [mass, Nat.mul_one] using h [a]

theorem successor {s t : S} (h : M.same s t) (a : A) (ha : 0 < M.weight s a) :
    M.same (M.next s a) (M.next t a) := by
  intro w
  apply Nat.mul_left_cancel ha
  have e := h (a :: w)
  simpa only [mass, ← M.weight_eq h a] using e

def stable (R : Setoid S) : Prop :=
  ∀ s t, R.r s t → ∀ a, M.weight s a = M.weight t a ∧
    (0 < M.weight s a → R.r (M.next s a) (M.next t a))

def predictive : Setoid S where
  r := M.same
  iseqv := ⟨fun _ _ => rfl, fun h w => (h w).symm, fun h g w => (h w).trans (g w)⟩

end Machine

def fork : Machine (Fin 3) Bool where
  weight s a := if (s == 2) == a then 1 else 0
  next s _ := if s = 1 then 2 else s

def hidden : Machine (Fin 3) Bool where
  weight := fork.weight
  next s a := if a then fork.next s a else s

end Predictive

def binDecodeTable : Array Nat := #[0, 2, 1, 12, 3, 9, 6, 14, 5, 11, 8, 13, 4, 10, 7]
def binDecodeMutTable : Array Nat := #[12, 2, 1, 12, 3, 9, 6, 14, 5, 11, 8, 13, 4, 10, 7]
def binFirstTable : Array Nat := #[0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2]
def binJointTable : Array Nat := #[0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 12, 13, 14, 12, 13, 14]
def binRootTable : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2]
def binSupportTable : Array Nat := #[0, 0, 0, 2, 2, 2, 1, 1, 1, 4, 12, 8, 6, 14, 10, 5, 13, 9, 3, 11, 7, 3, 11, 7, 3, 11, 7]

def binDecode (x : Nat) : Nat := binDecodeTable.getD x 0
def binDecodeMut (x : Nat) : Nat := binDecodeMutTable.getD x 0
def binFirst (x : Nat) : Nat := binFirstTable.getD x 0
def binJoint (x : Nat) : Nat := binJointTable.getD x 0
def binRoot (x : Nat) : Nat := binRootTable.getD x 0
def binSupport (x : Nat) : Nat := binSupportTable.getD x 0

end BenchBase
`
