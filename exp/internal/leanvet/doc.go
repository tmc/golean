// Package leanvet implements static and environment-backed verification hygiene
// checks for Lean 4 Lake workspaces.
//
// leanvet has no Go AST dependencies and runs on any standalone Lean 4 project.
// Every run records explicit denominator counts ([vet.Examined]) and returns an
// error if no Lean files or required compiled modules can be found,
// preventing silent zero-denominator passes.
//
// In full mode (default, with compiled Modules), leanvet opens a
// [github.com/tmc/golean/environment.Session] to check transitive axioms against
// [github.com/tmc/golean/exp/internal/axioms.AxiomPolicy], unsafe, external or project-local
// @[implemented_by] theorem dependencies, weak-head-normalized True conclusions,
// and exact kernel-dependency orphan Checked witnesses.
//
// In explicit fast-preview mode (Fast=true), leanvet runs source-level preview
// checks (sorry/admit, user axioms, vacuous/contradictory hypotheses, and
// workspace-wide unreferenced Checked witnesses) without building .oleans.
package leanvet
