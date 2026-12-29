// Package fuzztape provides optional stateful property-testing, typed
// counterexample refutation, shrinking, and paired-control harnesses for
// GoLean using github.com/tmc/fuzztape.
//
// This package lives in an isolated nested Go module (exp/fuzztape/go.mod) so
// the root module stays independent of Fuzztape while this harness exercises
// exp/proofstate and exp/challenge with real Lean 4.37.1 workers, corpus
// persistence, and replay tokens.
//
// Two harnesses are provided:
//
//   - [NewWorkerMachine] drives the full GoLean worker lifecycle
//     (open, check, fork, try, try_many, cancel, edit, rebuild, restore,
//     release, close, reopen) and enforces stale-handle rejection, sibling
//     fork isolation, cancellation non-leakage, and independent replay
//     verification on every step.
//   - Typed refutation helpers ([RefuteLeftCancel], [RefuteBitVecMidpoint],
//     [RefutePredictive], [RefuteEqualityTable]) generate typed candidate
//     inputs via fuzztape.Gen, shrink counterexamples under failure-preserving
//     predicates, emit corpus files and replay tokens, link them through
//     challenge.TapeLink and golean.fuzztape/v1 JSON artifacts, and replay
//     reduced witnesses independently.
package fuzztape
