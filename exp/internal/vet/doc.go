// Package vet defines the shared diagnostic, report, and analyzer interfaces
// used by leanvet (Lean-only static and environment checks) and goleanvet
// (Go-to-Lean cross-boundary checks).
//
// Analyzers are small, deterministic functions returning structured
// [Diagnostic] values without modifying the inspected workspace.
package vet
