// Package proofstate provides a persistent, stateful Lean 4 tactic session
// backed by Elab.Tactic.SavedState checkpoints.
//
// # Trust Boundary and Evidence Kinds
//
// A [Session] executes Lean with enableInitializersExecution and
// importModules (loadExts := true) so tactics, metaprograms, elaborators,
// and user-defined syntax extensions work as in a normal Lean project.
// Consequently, proofstate MUST ONLY be opened on trusted local workspaces,
// and tactic outcomes ([State], [StepResult]) are provisional tactic evidence.
//
// Independent kernel evidence is produced by [Session.VerifyReplay] and
// [VerifyScript], which reconstruct a standalone Lean file, compile it in a
// fresh Lean process, extract the closed proof term into [synthesis.Candidate],
// check it in an independent [synthesis.Checker] (loadExts := false), and
// enforce an [axioms.AxiomPolicy].
//
// # Lifecycle and Binding
//
// Every [StateID] is opaque and bound to its [Session] and [Binding]
// (toolchain identity, build digest, source digest, imported modules, and
// Lean options). Modifying or rebuilding project inputs invalidates all
// handles and causes subsequent operations to return [ErrInputsChanged].
// Call [Session.Release] to free unneeded checkpoints, [Session.Restart] to
// restart the worker cleanly (invalidating prior handles), and [Session.Close]
// when done. The zero value of [Session] is not usable; obtain one with [Open].
package proofstate
