package prooftrace

import (
	"context"
	"errors"
	"fmt"
	"maps"
	"slices"
	"strings"

	"github.com/tmc/golean/exp/internal/axioms"
	"github.com/tmc/golean/exp/proofstate"
)

// CheckEvidence independently validates a [proofstate.ReplayEvidence] against
// expectedStatementID (when non-empty) and policy. It returns any disallowed
// axiom names and an error if the evidence cannot be scored as verified.
func CheckEvidence(ev proofstate.ReplayEvidence, expectedStatementID string, policy axioms.AxiomPolicy) ([]string, error) {
	if ev.KernelStatus == "sorry" || slices.Contains(ev.Axioms, "sorryAx") {
		return nil, ErrHasSorry
	}
	violations := policy.Disallowed(ev.Axioms)
	if len(violations) > 0 {
		return violations, fmt.Errorf("%w: %s", ErrPolicyViolation, strings.Join(violations, ", "))
	}
	if ev.StatementID == "" {
		return nil, fmt.Errorf("%w: missing statement identity", ErrStatementMismatch)
	}
	if expectedStatementID != "" && ev.StatementID != expectedStatementID {
		return nil, fmt.Errorf("%w: expected %s, got %s", ErrStatementMismatch, expectedStatementID, ev.StatementID)
	}
	if !ev.FreshProcessOK || ev.KernelStatus != "proved" || !ev.Verified {
		return nil, fmt.Errorf("%w: freshProcessOK=%t kernelStatus=%q verified=%t",
			ErrReplayUnverified, ev.FreshProcessOK, ev.KernelStatus, ev.Verified)
	}
	return nil, nil
}

// Replay independently replays t.FinalScript against the Lean project at dir
// using [proofstate.VerifyScript] (which runs both a fresh Lean process and an
// independent [github.com/tmc/golean/exp/synthesis.Checker] with
// loadExts := false), then enforces zero sorryAx, policy compliance, and
// original statement identity ([Trace.ExpectedStatementID]).
//
// If any verification check fails, the returned ReplayEvidence has
// Verified == false and a non-nil error describing the rejection.
func Replay(ctx context.Context, dir string, opts proofstate.OpenOptions, t Trace, policy axioms.AxiomPolicy) (proofstate.ReplayEvidence, error) {
	if t.Schema != "" && t.Schema != Schema {
		return proofstate.ReplayEvidence{}, fmt.Errorf("replay trace %q: %w: got %q", t.ID, ErrInvalidSchema, t.Schema)
	}
	if len(t.FinalScript) == 0 {
		return proofstate.ReplayEvidence{}, fmt.Errorf("replay trace %q: %w", t.ID, ErrEmptyScript)
	}
	stmt := strings.TrimSpace(t.Statement)
	if stmt == "" {
		stmt = strings.TrimSpace(t.Goal)
	}
	if stmt == "" {
		return proofstate.ReplayEvidence{}, fmt.Errorf("replay trace %q: empty statement", t.ID)
	}

	replayOpts := opts
	if len(replayOpts.Modules) == 0 {
		if len(t.Binding.Modules) > 0 {
			replayOpts.Modules = slices.Clone(t.Binding.Modules)
		} else if t.Module != "" {
			replayOpts.Modules = []string{t.Module}
		}
	}
	if len(replayOpts.Options) == 0 && len(t.Binding.Options) > 0 {
		replayOpts.Options = maps.Clone(t.Binding.Options)
	}

	ev, err := proofstate.VerifyScript(ctx, dir, replayOpts, t.Header, stmt, t.FinalScript, policy)
	if err != nil {
		ev.Verified = false
		if errors.Is(err, proofstate.ErrHasSorry) {
			return ev, fmt.Errorf("replay trace %q: %w", t.ID, ErrHasSorry)
		}
		return ev, fmt.Errorf("replay trace %q: %w", t.ID, err)
	}

	violations, checkErr := CheckEvidence(ev, t.ExpectedStatementID, policy)
	if len(violations) > 0 {
		ev.PolicyViolations = violations
	}
	if checkErr != nil {
		ev.Verified = false
		return ev, fmt.Errorf("replay trace %q: %w", t.ID, checkErr)
	}
	return ev, nil
}
