package proof

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"time"

	"github.com/tmc/golean/internal/proofworker"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/worker"
)

// VerifyReplay independently verifies completed state id against policy.
//
// It performs two independent checks:
//  1. Reconstructs a standalone Lean script from Script(id) and compiles it in
//     a fresh Lean process (FreshProcessOK).
//  2. Extracts the closed theorem declaration via Extract and checks it in an
//     independent loadExts := false kernel worker, verifying original statement
//     identity (StatementID), zero sorryAx, and AxiomPolicy compliance.
//
// Incomplete states return ErrNotComplete. Proofs using sorryAx return
// ErrHasSorry. Disallowed axioms return ErrPolicyViolation.
func (s *Session) VerifyReplay(ctx context.Context, id StateID, policy AxiomPolicy) (ReplayEvidence, error) {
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

	// Step 2: Extract closed theorem declaration and run independent
	// loadExts := false kernel verification.
	decl, stmtID, bodyID, err := s.extractLocked(ctx, id)
	if err != nil {
		return ReplayEvidence{}, err
	}
	kw, err := s.ensureKernelWorkerLocked(ctx)
	if err != nil {
		return ReplayEvidence{}, fmt.Errorf("open independent kernel checker: %w", err)
	}

	wireDecl, err := proofworker.DeclToWire(decl)
	if err != nil {
		return ReplayEvidence{}, fmt.Errorf("encode extracted theorem: %w", err)
	}
	wireDecl["cmd"] = "check_decl"
	wireDecl["envHandle"] = 0
	wireDecl["policy"] = policyWire(policy)

	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var kresp wireDeclResp
	if err := kw.Exchange(reqCtx, s.budget.MaxOutputBytes, wireDecl, &kresp); err != nil {
		kw.Stop()
		s.kernelWorker = nil
		return ReplayEvidence{}, s.mapRPCError(ctx, budgetTimeout, fmt.Errorf("independent kernel check: %w", err))
	}

	axs := kresp.axioms()
	if axs == nil {
		axs = []string{}
	}
	hasSorryAx := kresp.Code == "has_sorry" || slices.Contains(axs, "sorryAx")
	violations := policy.Disallowed(axs)
	policyRejected := kresp.Code == "policy_violation" || len(violations) > 0
	kernelOK := kresp.OK || kresp.Code == "policy_violation"
	kernelStatus := "invalid_proof"
	if hasSorryAx {
		kernelStatus = "sorry"
	} else if kernelOK {
		kernelStatus = "proved"
	}
	stmtMatch := stmtID == h.statementID

	ev := ReplayEvidence{
		Verified:         freshOK && kernelStatus == "proved" && !hasSorryAx && !policyRejected && stmtMatch,
		FreshProcessOK:   freshOK,
		KernelChecked:    kernelOK,
		KernelStatus:     kernelStatus,
		StatementID:      stmtID,
		BodyID:           bodyID,
		Axioms:           slices.Clone(axs),
		PolicyViolations: violations,
		Script:           scriptSrc,
		Provenance:       s.provenanceLocked(),
		Elapsed:          time.Since(start),
	}

	if err := s.checkFreshnessLocked(ctx); err != nil {
		return ReplayEvidence{}, err
	}
	if hasSorryAx {
		return ev, ErrHasSorry
	}
	if policyRejected && len(violations) == 0 {
		return ev, fmt.Errorf("kernel worker rejected axiom policy: %w", ErrPolicyViolation)
	}
	if len(violations) > 0 {
		return ev, fmt.Errorf("%s: %w", strings.Join(violations, ", "), ErrPolicyViolation)
	}
	if !kernelOK {
		return ev, fmt.Errorf("independent kernel check rejected proof (%s): %w", kresp.Error, ErrRejected)
	}
	if !stmtMatch {
		return ev, fmt.Errorf("statement ID mismatch (%s != %s): %w", stmtID, h.statementID, ErrRejected)
	}
	if !freshOK {
		return ev, fmt.Errorf("fresh process replay reported sorry: %w", ErrHasSorry)
	}
	return ev, nil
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

// ReplayScript opens a fresh Session for dir, replays headerSrc, stmt, and
// script from scratch, and returns independent ReplayEvidence under policy.
func ReplayScript(ctx context.Context, dir string, opts OpenOptions, headerSrc, stmt string, script []string, policy AxiomPolicy) (ReplayEvidence, error) {
	sess, err := Open(ctx, dir, opts)
	if err != nil {
		return ReplayEvidence{}, err
	}
	defer sess.Close()

	return sess.replay(ctx, headerSrc, stmt, script, policy)
}

// Prove checks a tactic script against stmt in the root environment and
// independently verifies the completed proof with [Session.VerifyReplay].
// Supply the tactics without a leading by. To screen candidates without
// starting a fresh Lean process for each one, use [Env.CheckProofs].
func (s *Session) Prove(ctx context.Context, stmt, tactics string, policy AxiomPolicy) (ReplayEvidence, error) {
	return s.replay(ctx, "", stmt, []string{tactics}, policy)
}

func (sess *Session) replay(ctx context.Context, headerSrc, stmt string, script []string, policy AxiomPolicy) (ReplayEvidence, error) {
	st, err := sess.Root().StartTheorem(ctx, headerSrc, stmt)
	if err != nil {
		return ReplayEvidence{}, err
	}
	ids := []StateID{st.ID}
	defer func() { sess.ReleaseState(context.WithoutCancel(ctx), ids...) }()
	curID := st.ID
	for i, tac := range script {
		step, err := sess.Try(ctx, curID, tac, Budget{})
		if err != nil {
			return ReplayEvidence{}, fmt.Errorf("replay step %d (%q): %w", i, tac, err)
		}
		if !step.OK || step.State == nil {
			binding := sess.Binding()
			return ReplayEvidence{
				Verified: false,
				Script:   renderReplayScript(binding.Modules, binding.Options, headerSrc, stmt, script),
			}, fmt.Errorf("replay step %d (%q) failed (%s): %w", i, tac, step.Error, ErrRejected)
		}
		curID = step.State.ID
		ids = append(ids, curID)
	}
	return sess.VerifyReplay(ctx, curID, policy)
}
