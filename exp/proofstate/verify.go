package proofstate

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"time"

	"github.com/tmc/golean/exp/internal/axioms"
	"github.com/tmc/golean/exp/synthesis"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/worker"
)

// VerifyReplay independently verifies completed state id against policy.
//
// It performs two independent checks:
//  1. Reconstructs a standalone Lean script from Script(id) and compiles it in
//     a fresh Lean process (FreshProcessOK).
//  2. Extracts the closed statement and proof term via Extract(ctx, id) and
//     checks it in an independent synthesis.Checker (loadExts := false),
//     verifying original statement identity (StatementID), KernelStatus == "proved",
//     zero sorryAx, and axioms.AxiomPolicy compliance.
//
// Incomplete states return ErrNotComplete. States containing or depending on
// sorryAx return ErrHasSorry.
func (s *Session) VerifyReplay(ctx context.Context, id StateID, policy axioms.AxiomPolicy) (ReplayEvidence, error) {
	start := time.Now()
	s.mu.Lock()
	defer s.mu.Unlock()

	if s.closed {
		return ReplayEvidence{}, ErrSessionClosed
	}
	if err := s.checkFreshnessLocked(ctx); err != nil {
		return ReplayEvidence{}, err
	}
	h, err := s.lookupHandleLocked(id)
	if err != nil {
		return ReplayEvidence{}, err
	}
	if !h.complete {
		return ReplayEvidence{}, ErrNotComplete
	}
	if h.hasSorry {
		return ReplayEvidence{}, ErrHasSorry
	}

	steps, err := s.scriptLocked(id)
	if err != nil {
		return ReplayEvidence{}, err
	}
	scriptSrc := renderReplayScript(s.binding.Modules, s.binding.Options, h.headerSrc, h.stmt, steps)

	// Step 1: Fresh Lean process compilation of the reconstructed standalone script.
	freshOK, err := s.runFreshProcessReplayLocked(ctx, scriptSrc)
	if err != nil {
		if ctx.Err() != nil {
			return ReplayEvidence{}, ctx.Err()
		}
		return ReplayEvidence{}, fmt.Errorf("replay in fresh Lean process: %w", err)
	}

	// Step 2: Independent kernel verification via exp/synthesis.Checker (loadExts := false).
	cand, err := s.extractLocked(ctx, id)
	if err != nil {
		return ReplayEvidence{}, err
	}
	stmtID, err := cand.Statement.ID(cand.Parameters)
	if err != nil {
		return ReplayEvidence{}, fmt.Errorf("compute statement ID: %w", err)
	}
	bodyID, err := cand.Proof.ID(cand.Parameters)
	if err != nil {
		return ReplayEvidence{}, fmt.Errorf("compute body ID: %w", err)
	}

	checker, err := s.ensureCheckerLocked(ctx)
	if err != nil {
		return ReplayEvidence{}, fmt.Errorf("open independent synthesis checker: %w", err)
	}
	results, prov, err := checker.Check(ctx, []synthesis.Candidate{cand})
	if err != nil {
		s.closeCheckerLocked()
		return ReplayEvidence{}, fmt.Errorf("independent kernel check: %w", err)
	}
	if len(results) != 1 {
		return ReplayEvidence{}, fmt.Errorf("independent kernel check returned %d results", len(results))
	}
	res := results[0]
	violations := policy.Disallowed(res.Axioms)
	hasSorryAx := res.Status == "sorry" || slices.Contains(res.Axioms, "sorryAx")
	stmtMatch := stmtID == h.statementID

	ev := ReplayEvidence{
		Verified:         freshOK && res.Status == "proved" && !hasSorryAx && len(violations) == 0 && stmtMatch,
		FreshProcessOK:   freshOK,
		KernelStatus:     res.Status,
		StatementID:      stmtID,
		BodyID:           bodyID,
		Axioms:           slices.Clone(res.Axioms),
		PolicyViolations: violations,
		Script:           scriptSrc,
		Provenance:       prov,
		Elapsed:          time.Since(start),
	}

	// Re-verify project freshness after independent checks.
	if err := s.checkFreshnessLocked(ctx); err != nil {
		return ReplayEvidence{}, err
	}
	if hasSorryAx {
		return ev, ErrHasSorry
	}
	return ev, nil
}

func (s *Session) ensureCheckerLocked(ctx context.Context) (*synthesis.Checker, error) {
	if s.checker != nil {
		return s.checker, nil
	}
	c, err := synthesis.Open(ctx, s.root, s.binding.Modules)
	if err != nil {
		return nil, err
	}
	s.checker = c
	return c, nil
}

func (s *Session) runFreshProcessReplayLocked(ctx context.Context, scriptSrc string) (bool, error) {
	tmp, err := os.MkdirTemp("", "golean-replay-")
	if err != nil {
		return false, err
	}
	defer os.RemoveAll(tmp)

	replayFile := filepath.Join(tmp, "Replay.lean")
	if err := os.WriteFile(replayFile, []byte(scriptSrc), 0600); err != nil {
		return false, err
	}

	runCtx := ctx
	if _, ok := runCtx.Deadline(); !ok {
		var cancel context.CancelFunc
		runCtx, cancel = context.WithTimeout(runCtx, 2*time.Minute)
		defer cancel()
	}

	cmd := lake.Command(runCtx, s.tc, s.root, "env", "lean", replayFile)
	cmd.Env = append(cmd.Env, "LEAN_ABORT_ON_PANIC=1")
	res, err := worker.RunCaptured(runCtx, cmd, nil, 1<<20, 1<<20, false)
	if err != nil {
		return false, err
	}
	combined := string(res.Stdout) + "\n" + string(res.Stderr)
	if strings.Contains(combined, "declaration uses 'sorry'") {
		return false, nil
	}
	return true, nil
}

func renderReplayScript(modules []string, options map[string]string, headerSrc, stmt string, steps []string) string {
	var b strings.Builder
	for _, m := range modules {
		fmt.Fprintf(&b, "import %s\n", m)
	}
	if len(options) > 0 {
		keys := make([]string, 0, len(options))
		for k := range options {
			keys = append(keys, k)
		}
		slices.Sort(keys)
		for _, k := range keys {
			fmt.Fprintf(&b, "set_option %s %s\n", k, options[k])
		}
	}
	if strings.TrimSpace(headerSrc) != "" {
		b.WriteString("\n")
		b.WriteString(strings.TrimRight(headerSrc, "\n"))
		b.WriteString("\n")
	}
	b.WriteString("\ntheorem _golean_replay : ")
	b.WriteString(strings.TrimSpace(stmt))
	b.WriteString(" := by\n")
	for _, step := range steps {
		norm := strings.ReplaceAll(step, "\r\n", "\n")
		for _, line := range strings.Split(norm, "\n") {
			b.WriteString("  ")
			b.WriteString(line)
			b.WriteString("\n")
		}
	}
	return b.String()
}

// VerifyScript opens a fresh Session for dir, replays headerSrc, stmt, and
// script from scratch, and returns independent ReplayEvidence under policy.
func VerifyScript(ctx context.Context, dir string, opts OpenOptions, headerSrc, stmt string, script []string, policy axioms.AxiomPolicy) (ReplayEvidence, error) {
	sess, err := Open(ctx, dir, opts)
	if err != nil {
		return ReplayEvidence{}, err
	}
	defer sess.Close()

	st, err := sess.StartTheorem(ctx, headerSrc, stmt)
	if err != nil {
		return ReplayEvidence{}, err
	}
	curID := st.ID
	for i, tac := range script {
		step, err := sess.Try(ctx, curID, tac, opts.Budget)
		if err != nil {
			return ReplayEvidence{}, fmt.Errorf("replay step %d (%q): %w", i, tac, err)
		}
		if !step.OK || step.State == nil {
			return ReplayEvidence{
				Verified: false,
				Script:   renderReplayScript(sess.Binding().Modules, opts.Options, headerSrc, stmt, script),
			}, fmt.Errorf("replay step %d (%q) failed: %s", i, tac, step.Error)
		}
		curID = step.State.ID
	}
	return sess.VerifyReplay(ctx, curID, policy)
}
