// Package goleanvet analyzes the Go-to-Lean verification boundary across Go
// extractors, wire bridges, fallback evaluators, and Lean 4 formalizations.
//
// goleanvet parses Go packages with go/parser and go/ast so it runs in fast
// mode even when a target Go package has in-flight build errors, and composes
// cleanly with [github.com/tmc/golean/exp/internal/leanvet] for Lean-side hygiene:
//
//   - wire-parity: compares Lean @[export] wire tags, subkinds, and verdicts
//     against Go encoders, fallback evaluators, and verdict matchers.
//   - dead-unknown: detects read-only unknown fields with zero true writes,
//     bounded CFG/search loops whose step cap never propagates truncation, and
//     verdict classifiers that accept zero-obligation runs.
//   - dropped-fields: detects parsed-IR struct fields written during parsing
//     but never read, skip-only dynamic-address fields, and offset-only
//     disjointness helpers that ignore access width.
//   - bridge-islands: flags duplicate Go bridge frontends and Lean verification
//     subsystems unreachable from any Go entrypoint.
package goleanvet
