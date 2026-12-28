// Package prooftrace defines a deterministic JSON and JSONL trace format for
// Lean proof search attempts and independent proof replay verification.
//
// A [Trace] records every tactic trial—both successes and failures—alongside
// the [proofstate.Binding] snapshot, per-step goal counts, remaining goals,
// heartbeat usage, elapsed time, optional [challenge.TapeLink], and final
// independent [proofstate.ReplayEvidence].
//
// # Trust and Scoring Rules
//
// Tactic execution outcomes recorded in [Trace.Steps] are provisional tactic
// evidence. A trace is only scorable ([Trace.ScoreVerified]) after independent
// verification via [Replay] or [CheckEvidence] confirms all of the following:
//
//   - a fresh Lean process compiled the standalone reconstructed script,
//   - an independent [github.com/tmc/golean/exp/synthesis.Checker]
//     (loadExts := false) returned kernel status "proved",
//   - the proof does not depend on sorryAx,
//   - all transitive axioms satisfy the caller's [axioms.AxiomPolicy], and
//   - when [Trace.ExpectedStatementID] is set, it matches the independently
//     computed statement identity [proofstate.ReplayEvidence.StatementID].
//
// Basic usage:
//
//	var buf bytes.Buffer
//	if err := prooftrace.WriteJSON(&buf, tr); err != nil {
//		return err
//	}
//	got, err := prooftrace.ReadJSON(&buf)
//	if err != nil {
//		return err
//	}
//	ev, err := prooftrace.Replay(ctx, projectDir, opts, got, axioms.CoreAxiomPolicy())
package prooftrace
