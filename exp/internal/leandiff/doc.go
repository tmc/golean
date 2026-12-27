// Package leandiff compares Lean 4 declaration snapshots across builds,
// commits, or toolchains while preserving explicit evidence and coverage
// boundaries.
//
// Supported snapshot formats (auto-detected by [Parse] and [LoadFile]):
//   - Native leandiff snapshot envelopes (schema "golean.leandiff.snapshot/v1")
//   - JSON arrays or JSONL streams of [github.com/tmc/golean/environment.Declaration]
//   - JSON arrays or JSONL streams of [github.com/tmc/golean/environment.Inspection]
//   - JSON arrays or JSONL streams of [github.com/tmc/golean/environment.Summary]
//   - 6-tuple JSONL rows: [module, name, type, canonicalTypeHash, exactTypeHash, buildSHA256]
//
// [Capture] captures a native snapshot from a built Lean 4 project by combining
// [github.com/tmc/golean/environment.Session.Inspect] with per-declaration
// [github.com/tmc/golean/environment.Session.Lookup] to hash declaration bodies
// in Go without modifying Lean inspection scripts.
//
// Soundness rule: [Compare] never infers semantic equivalence from a matching
// type hash alone. Whenever either snapshot lacks declaration kinds, type
// hashes, bodies, dependencies, or axioms, or whenever a compared declaration
// depends on a symbol absent from either snapshot, [Report.Complete] is false,
// [Report.Status] is [StatusIncomplete], and affected declarations carry
// [CategoryUnknownCoverage] with explicit unavailable evidence.
package leandiff
