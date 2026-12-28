package prooftrace

import (
	"bufio"
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"slices"
	"strings"

	"github.com/tmc/golean/exp/challenge"
	"github.com/tmc/golean/exp/proofstate"
)

// Schema identifies the wire format version of serialized proof traces.
const Schema = "golean.prooftrace/v1"

// Sentinel errors returned by trace decoding and independent replay.
var (
	// ErrInvalidSchema indicates a trace has an unsupported or missing schema.
	ErrInvalidSchema = errors.New("invalid prooftrace schema")

	// ErrEmptyScript indicates Replay was called on a trace with no final script.
	ErrEmptyScript = errors.New("empty final tactic script")

	// ErrStatementMismatch indicates the replayed statement identity does not
	// match Trace.ExpectedStatementID.
	ErrStatementMismatch = errors.New("statement identity mismatch")

	// ErrHasSorry indicates the replayed proof contains or depends on sorryAx.
	ErrHasSorry = errors.New("proof contains sorry")

	// ErrPolicyViolation indicates the replayed proof uses axioms disallowed by
	// the configured AxiomPolicy.
	ErrPolicyViolation = errors.New("axiom policy violation")

	// ErrReplayUnverified indicates independent replay failed verification.
	ErrReplayUnverified = errors.New("proof replay not verified")
)

// Outcome classifies a single tactic attempt in a proof trace.
type Outcome string

const (
	// OutcomeClosed indicates the tactic closed all goals with zero sorry.
	OutcomeClosed Outcome = "closed"

	// OutcomeProgress indicates the tactic succeeded and changed the goal state
	// while leaving at least one open goal.
	OutcomeProgress Outcome = "progress"

	// OutcomeNoProgress indicates the tactic succeeded without changing goals
	// and without closing the proof.
	OutcomeNoProgress Outcome = "no_progress"

	// OutcomeFailed indicates the tactic failed to elaborate or apply.
	OutcomeFailed Outcome = "failed"

	// OutcomeBudgetExceeded indicates the tactic tripped a heartbeat, recursion,
	// or time budget limit.
	OutcomeBudgetExceeded Outcome = "budget_exceeded"

	// OutcomeSorryRejected indicates the tactic introduced or relied on sorry.
	OutcomeSorryRejected Outcome = "sorry_rejected"
)

// Valid reports whether o is a recognized Outcome constant.
func (o Outcome) Valid() bool {
	switch o {
	case OutcomeClosed, OutcomeProgress, OutcomeNoProgress, OutcomeFailed, OutcomeBudgetExceeded, OutcomeSorryRejected:
		return true
	default:
		return false
	}
}

// ClassifyStep maps a proofstate.StepResult to its canonical Outcome.
func ClassifyStep(res proofstate.StepResult) Outcome {
	if res.BudgetExceeded {
		return OutcomeBudgetExceeded
	}
	if !res.OK || res.State == nil {
		return OutcomeFailed
	}
	if res.State.HasSorry {
		return OutcomeSorryRejected
	}
	if res.State.Complete {
		return OutcomeClosed
	}
	if res.Progress {
		return OutcomeProgress
	}
	return OutcomeNoProgress
}

// Attempt records one tactic trial against a saved proof state, capturing both
// successes and failures.
type Attempt struct {
	Seq            int                `json:"seq"`
	Parent         proofstate.StateID `json:"parent,omitempty"`
	Result         proofstate.StateID `json:"result,omitempty"`
	Candidate      string             `json:"candidate,omitempty"`
	Module         string             `json:"module,omitempty"`
	Tactic         string             `json:"tactic"`
	OK             bool               `json:"ok"`
	Outcome        Outcome            `json:"outcome"`
	Progress       bool               `json:"progress"`
	Complete       bool               `json:"complete"`
	HasSorry       bool               `json:"hasSorry,omitempty"`
	GoalsBefore    int                `json:"goalsBefore"`
	GoalsAfter     int                `json:"goalsAfter"`
	RemainingGoals []string           `json:"remainingGoals,omitempty"`
	Heartbeats     uint64             `json:"heartbeats"`
	ElapsedNS      int64              `json:"elapsedNs"`
	BudgetExceeded bool               `json:"budgetExceeded,omitempty"`
	Error          string             `json:"error,omitempty"`
}

// Trace is a deterministic, self-contained record of a proof search run.
type Trace struct {
	Schema              string                     `json:"schema"`
	ID                  string                     `json:"id,omitempty"`
	Binding             proofstate.Binding         `json:"binding"`
	Module              string                     `json:"module,omitempty"`
	Header              string                     `json:"header,omitempty"`
	Statement           string                     `json:"statement,omitempty"`
	Goal                string                     `json:"goal,omitempty"`
	ExpectedStatementID string                     `json:"expectedStatementID,omitempty"`
	Steps               []Attempt                  `json:"steps"`
	FinalScript         []string                   `json:"finalScript,omitempty"`
	Evidence            *proofstate.ReplayEvidence `json:"evidence,omitempty"`
	Tape                *challenge.TapeLink        `json:"tape,omitempty"`
	ScoreVerified       bool                       `json:"scoreVerified"`
	PolicyViolations    []string                   `json:"policyViolations,omitempty"`
	Notes               []string                   `json:"notes,omitempty"`
}

// Validate checks that t has a valid schema and valid step outcomes.
func (t Trace) Validate() error {
	if t.Schema != Schema {
		return fmt.Errorf("%w: got %q, want %q", ErrInvalidSchema, t.Schema, Schema)
	}
	for i, step := range t.Steps {
		if !step.Outcome.Valid() {
			return fmt.Errorf("trace step %d: invalid outcome %q", i, step.Outcome)
		}
	}
	return nil
}

func normalizeTrace(t Trace) (Trace, error) {
	if t.Schema == "" {
		t.Schema = Schema
	}
	if err := t.Validate(); err != nil {
		return Trace{}, err
	}
	if t.Steps == nil {
		t.Steps = []Attempt{}
	} else {
		steps := make([]Attempt, len(t.Steps))
		for i, s := range t.Steps {
			s.RemainingGoals = slices.Clone(s.RemainingGoals)
			steps[i] = s
		}
		t.Steps = steps
	}
	t.Binding.Modules = slices.Clone(t.Binding.Modules)
	t.FinalScript = slices.Clone(t.FinalScript)
	if len(t.PolicyViolations) > 0 {
		v := slices.Clone(t.PolicyViolations)
		slices.Sort(v)
		t.PolicyViolations = slices.Compact(v)
	}
	t.Notes = slices.Clone(t.Notes)
	return t, nil
}

// WriteJSON encodes t as deterministic indented JSON followed by a newline.
// An empty Schema field is populated with [Schema].
func WriteJSON(w io.Writer, t Trace) error {
	norm, err := normalizeTrace(t)
	if err != nil {
		return fmt.Errorf("write prooftrace json: %w", err)
	}
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(norm); err != nil {
		return fmt.Errorf("encode prooftrace json: %w", err)
	}
	if _, err := w.Write(buf.Bytes()); err != nil {
		return fmt.Errorf("write prooftrace json: %w", err)
	}
	return nil
}

// ReadJSON decodes exactly one [Trace] from r and validates its schema and
// step outcomes. Unknown fields and trailing data are rejected.
func ReadJSON(r io.Reader) (Trace, error) {
	dec := json.NewDecoder(r)
	dec.DisallowUnknownFields()
	var t Trace
	if err := dec.Decode(&t); err != nil {
		return Trace{}, fmt.Errorf("decode prooftrace json: %w", err)
	}
	if err := dec.Decode(new(any)); err != io.EOF {
		return Trace{}, fmt.Errorf("decode prooftrace json: trailing data")
	}
	if err := t.Validate(); err != nil {
		return Trace{}, fmt.Errorf("validate prooftrace: %w", err)
	}
	if t.Steps == nil {
		t.Steps = []Attempt{}
	}
	return t, nil
}

// WriteJSONL encodes traces as deterministic JSON Lines (one compact JSON
// object per line).
func WriteJSONL(w io.Writer, traces []Trace) error {
	for i, t := range traces {
		norm, err := normalizeTrace(t)
		if err != nil {
			return fmt.Errorf("write prooftrace jsonl record %d: %w", i, err)
		}
		var buf bytes.Buffer
		enc := json.NewEncoder(&buf)
		enc.SetEscapeHTML(false)
		if err := enc.Encode(norm); err != nil {
			return fmt.Errorf("encode prooftrace jsonl record %d: %w", i, err)
		}
		if _, err := w.Write(buf.Bytes()); err != nil {
			return fmt.Errorf("write prooftrace jsonl record %d: %w", i, err)
		}
	}
	return nil
}

// ReadJSONL reads newline-delimited [Trace] records from r, skipping blank
// lines and validating every record.
func ReadJSONL(r io.Reader) ([]Trace, error) {
	br := bufio.NewReader(r)
	traces := []Trace{}
	lineNum := 0
	for {
		line, err := br.ReadString('\n')
		if err != nil && err != io.EOF {
			return nil, fmt.Errorf("read prooftrace jsonl line %d: %w", lineNum+1, err)
		}
		lineNum++
		trimmed := strings.TrimSpace(line)
		if trimmed != "" {
			t, derr := ReadJSON(strings.NewReader(trimmed))
			if derr != nil {
				return nil, fmt.Errorf("read prooftrace jsonl line %d: %w", lineNum, derr)
			}
			traces = append(traces, t)
		}
		if err == io.EOF {
			break
		}
	}
	return traces, nil
}
