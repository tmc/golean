package challenge

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"time"

	"github.com/tmc/golean/exp/internal/axioms"
)

// Status classifies the verdict of a challenge evaluation.
type Status string

const (
	// StatusPassed indicates that the checked claim held across the evaluated
	// domain and satisfied non-vacuity requirements where applicable.
	StatusPassed Status = "passed"
	// StatusRefuted indicates that a concrete witness falsified the claim or
	// violated a kernel/policy control.
	StatusRefuted Status = "refuted"
	// StatusInconclusive indicates that evaluation could not reach a verdict
	// (for example due to context timeout or evaluator error). Timeouts and
	// evaluator errors must always use StatusInconclusive.
	StatusInconclusive Status = "inconclusive"
	// StatusError indicates an unexpected harness or contract error.
	StatusError Status = "error"
)

// FailureClass categorizes why a challenge check refuted a claim or ended
// inconclusively.
type FailureClass string

const (
	FailureMissingPremise       FailureClass = "missing_premise"
	FailureVacuousGuard         FailureClass = "vacuous_guard"
	FailureWrongMapping         FailureClass = "wrong_mapping"
	FailureStaleResult          FailureClass = "stale_result"
	FailureSorry                FailureClass = "sorry"
	FailureDistinguishingSuffix FailureClass = "distinguishing_suffix"
	FailureInvalidExplanation   FailureClass = "invalid_explanation"
	FailureTimeout              FailureClass = "timeout"
	FailureEvalError            FailureClass = "eval_error"
)

// Witness kind constants identify the structure of a [Witness].
const (
	WitnessCountermodel         = "countermodel"
	WitnessCounterexample       = "counterexample"
	WitnessDistinguishingSuffix = "distinguishing_suffix"
	WitnessNonVacuity           = "nonvacuity"
	WitnessKernelRejection      = "kernel_rejection"
)

// Witness records concrete evidence supporting a refutation or policy failure.
type Witness struct {
	Kind           string            `json:"kind"`
	Domain         string            `json:"domain,omitempty"`
	Inputs         map[string]string `json:"inputs,omitempty"`
	PremisesHeld   bool              `json:"premises_held"`
	ConclusionHeld bool              `json:"conclusion_held"`
	Expected       string            `json:"expected,omitempty"`
	Observed       string            `json:"observed,omitempty"`
	Suffix         []bool            `json:"suffix,omitempty"`
	Detail         string            `json:"detail,omitempty"`
}

// TapeLink links a challenge result to a reproducible fuzz tape and optional
// shrunk corpus entry.
type TapeLink struct {
	OriginalTapeHex string `json:"original_tape_hex,omitempty"`
	ReducedTapeHex  string `json:"reduced_tape_hex,omitempty"`
	OriginalSHA256  string `json:"original_sha256,omitempty"`
	ReducedSHA256   string `json:"reduced_sha256,omitempty"`
	ReplayToken     string `json:"replay_token,omitempty"`
	CorpusPath      string `json:"corpus_path,omitempty"`
	GeneratorRev    string `json:"generator_rev,omitempty"`
	Seed            uint64 `json:"seed,omitempty"`
	OriginalLen     int    `json:"original_len,omitempty"`
	ReducedLen      int    `json:"reduced_len,omitempty"`
}

// NewTapeLink constructs a [TapeLink] with hex encodings, SHA-256 digests, and
// byte lengths populated from original and reduced tape bytes.
func NewTapeLink(original, reduced []byte, replayToken, corpusPath, generatorRev string, seed uint64) *TapeLink {
	link := &TapeLink{
		ReplayToken:  replayToken,
		CorpusPath:   corpusPath,
		GeneratorRev: generatorRev,
		Seed:         seed,
		OriginalLen:  len(original),
		ReducedLen:   len(reduced),
	}
	if len(original) > 0 {
		link.OriginalTapeHex = hex.EncodeToString(original)
		sum := sha256.Sum256(original)
		link.OriginalSHA256 = hex.EncodeToString(sum[:])
	}
	if len(reduced) > 0 {
		link.ReducedTapeHex = hex.EncodeToString(reduced)
		sum := sha256.Sum256(reduced)
		link.ReducedSHA256 = hex.EncodeToString(sum[:])
	}
	return link
}

// NonVacuityReport summarizes how many checked inputs satisfied a law's
// precondition or guard.
type NonVacuityReport struct {
	SatisfyingCount int               `json:"satisfying_count"`
	TotalChecked    int               `json:"total_checked"`
	Accepted        bool              `json:"accepted"`
	Sample          map[string]string `json:"sample,omitempty"`
	Reason          string            `json:"reason,omitempty"`
}

// Result records the outcome of evaluating a single obligation or control.
type Result struct {
	ObligationID    string            `json:"obligation_id,omitempty"`
	Name            string            `json:"name,omitempty"`
	Status          Status            `json:"status"`
	FailureClass    FailureClass      `json:"failure_class,omitempty"`
	ExpectedFailure FailureClass      `json:"expected_failure,omitempty"`
	IsMutation      bool              `json:"is_mutation,omitempty"`
	Detected        bool              `json:"detected,omitempty"`
	Witness         *Witness          `json:"witness,omitempty"`
	NonVacuity      *NonVacuityReport `json:"non_vacuity,omitempty"`
	Tape            *TapeLink         `json:"tape,omitempty"`
	Diagnostics     string            `json:"diagnostics,omitempty"`
	Bounds          map[string]int    `json:"bounds,omitempty"`
	Elapsed         time.Duration     `json:"elapsed,omitempty"`
}

// Validate checks that r obeys the soundness invariants of [Status] and
// [FailureClass]. In particular, timeouts and evaluator errors must always
// carry [StatusInconclusive].
func (r Result) Validate() error {
	switch r.Status {
	case StatusPassed, StatusRefuted, StatusInconclusive, StatusError:
	default:
		return fmt.Errorf("invalid status %q", r.Status)
	}
	if r.FailureClass == FailureTimeout || r.FailureClass == FailureEvalError {
		if r.Status != StatusInconclusive {
			return fmt.Errorf("failure class %q requires status %q, got %q", r.FailureClass, StatusInconclusive, r.Status)
		}
	}
	if r.Status == StatusRefuted && r.FailureClass == "" {
		return fmt.Errorf("refuted result requires a failure class")
	}
	return nil
}

// PairedControlResult pairs a clean control that must pass with a seeded
// mutation that must be refuted with its expected failure class.
type PairedControlResult struct {
	ControlName string `json:"control_name"`
	Clean       Result `json:"clean"`
	Mutation    Result `json:"mutation"`
	Passed      bool   `json:"passed"`
	Notes       string `json:"notes,omitempty"`
}

// CoreAxiomPolicy returns the standard Lean kernel axiom policy allowing only
// propext, Classical.choice, and Quot.sound.
func CoreAxiomPolicy() axioms.AxiomPolicy {
	return axioms.CoreAxiomPolicy()
}

func inconclusiveResult(name string, class FailureClass, err error, start time.Time) Result {
	diag := ""
	if err != nil {
		diag = err.Error()
	}
	return Result{
		Name:         name,
		Status:       StatusInconclusive,
		FailureClass: class,
		Diagnostics:  diag,
		Elapsed:      time.Since(start),
	}
}
