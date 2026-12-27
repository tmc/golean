// Package rehearse runs dry-run Lean 4 toolchain upgrade rehearsals across
// GoLean's five verification layers without modifying repository pins, fetching
// toolchains, or mutating consumer source trees.
//
// A rehearsal compares two already-installed local Lean releases (-from and -to)
// in isolated temporary directories and emits a deterministic report with schema
// [Schema] ("golean.rehearse/v1"):
//
//  1. Prerequisites & toolchain profiles: resolves local elan installations
//     (embedded, embedded-subprocess, candidate-unembedded, or explicit profile
//     JSON), checks runtime digest qualification, and diffs revisions, headers,
//     counter models, and exclusion lists.
//  2. Binding regeneration & ABI surface diff: runs libgen's gen-lean and -check
//     in scratch, verifies byte-for-byte reproducibility against checked-in
//     liblean/ for the matching release, and diffs surface.json declarations and
//     inline C comparison coverage.
//  3. Native runtime & C comparison counts: runs root, liblean, and every
//     TestInline/<fn> subtest in scratch via go test -json, failing on any
//     failure or silent skip.
//  4. Query, compiler & audit checks on a copied sample: copies a trusted sample
//     project (excluding .lake and .git) into two temp copies pinned to -from
//     and -to, then checks lake, core elaboration, lake build, environment
//     queries, compiler.Inspect, bind.Generate (on the checked-in release), and
//     leanvet.
//  5. Declaration diff: captures body-enriched snapshots via
//     [leandiff.CaptureWithToolchain] on both built temp copies and classifies
//     semantic regressions separately from stdlib-only transitive externDeps
//     churn.
//
// Status taxonomy:
//   - [StatusPassed]: invariant held with no drift.
//   - [StatusExpectedChange]: expected cross-release delta, including verified
//     and disclosed external standard-library exclusions.
//   - [StatusFailed]: regression, build/check failure, or unretired loss.
//   - [StatusIncomplete]: missing required verification evidence or unverified
//     local/unclassified dependencies lacking standard-library origin proof.
//   - [StatusSkipped]: explicitly disabled by flag or intentionally inapplicable.
//   - [StatusMissingPrerequisite]: missing local toolchain, libgen, clang, or sample.
//
// Safety guarantees:
//   - Never runs elan to install or fetch toolchains.
//   - Never modifies lean-toolchain, liblean/, or sample source trees.
//   - Refuses to build external sample paths unless [Options.TrustSample] is set.
package rehearse
