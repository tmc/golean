// Package mcp implements a stdlib-only Model Context Protocol (MCP) stdio
// JSON-RPC 2.0 server exposing GoLean's Lean 4 proof-state, search, export,
// bounded challenge, and independent kernel verification services.
//
// # Trust Boundary
//
// A [Server] requires an explicit trusted local workspace root ([Config.Root])
// and refuses to start if Root is empty or not an existing directory. Every
// file and project path accepted by a tool is resolved through
// [path/filepath.EvalSymlinks] and verified to stay within Root, rejecting
// parent-directory escapes and symlinks pointing outside Root. The server
// exposes no shell or file-write tools. Lean inputs and project code can run
// with the server's permissions. Only connect trusted clients and projects.
//
// # Epistemic Separation
//
// Every tool response includes an explicit "evidence_kind" field distinguishing
// the strength and provenance of the result:
//
//   - "editor": advisory diagnostics from [github.com/tmc/golean/editor.Session]
//     ("advisory": true, "kernel_verified": false). Never kernel proof evidence.
//   - "tactic_provisional": interactive tactic states and step outcomes from
//     [github.com/tmc/golean/exp/proofstate] ("kernel_verified": false).
//     Provisional until independently replayed and checked.
//   - "kernel_verified": independent fresh Lean process replay and/or
//     [github.com/tmc/golean/exp/synthesis.Checker] (loadExts := false) under
//     [github.com/tmc/golean/exp/internal/axioms.AxiomPolicy]
//     ("kernel_verified": true only when all kernel and policy checks pass).
//   - "index": structural metadata from [github.com/tmc/golean/exp/internal/leanindex],
//     [github.com/tmc/golean/exp/search], or [github.com/tmc/golean/exp/synthesis.Export].
//   - "challenge": bounded refutation and paired-control evaluations from
//     [github.com/tmc/golean/exp/challenge].
package mcp
