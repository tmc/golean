// Package batchinspect runs batched Lean environment inspections with
// batch-scoped input hashing and provisional-until-validated results.
//
// By default ([ModeMutable]), a [Session] delegates every operation to
// [environment.OpenSession], hashing project inputs before and after each
// individual request. Callers working on an immutable build snapshot can
// explicitly opt into [ModeImmutable], which hashes project inputs once before
// a batch and once after, keeping all results provisional until the closing
// digest matches.
//
// Two batch interfaces enforce the consumption boundary:
//
//   - [Session.RunBatch] executes a static slice of requests (grouped by module
//     to reuse a warm worker) and returns results in request order only after
//     post-batch validation succeeds.
//   - [Session.Do] runs an adaptive workflow through [Tx] (for example,
//     discovering declaration names, inspecting them, and looking up selected
//     declarations) within a single immutable batch. Payload-bearing calls on
//     [Tx] return opaque handles ([ListRef], [DeclRef], [SummaryRef],
//     [InspectRef]) whose values can only be read from the committed
//     [*BatchResult] returned after validation succeeds.
//
// If project build inputs change during a batch, [Session.RunBatch] and
// [Session.Do] discard all provisional results, terminate the worker process,
// and return [ErrInputsChanged]. When [Options.CheckStaleSources] is enabled,
// pre-existing stale or missing local builds fail with [ErrStaleBuild], and
// mid-batch .lean edits fail with [ErrInputsChanged] without altering
// [environment.Provenance.BuildSHA256].
package batchinspect
