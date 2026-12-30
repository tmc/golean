# Release notes

## Unreleased

- GoLean now tries installed exact Lean pins without an embedded profile
  for subprocess work. Known revisions remain enforced. Unprofiled pins
  trust the local installation and trigger worker compatibility checks.
  `golean doctor` reports the distinction. Native requirements are unchanged.
- `proof.Env.CheckProofs` shares input checks across a batch and discards
  results on detected changes. `proof.Session.Prove` runs a tactic script
  and returns independent replay evidence under an explicit axiom policy.
- macOS and Linux reuse successful worker compatibility probes across
  processes. Set `GOLEAN_QUERY_CACHE=off` to force fresh probes.
- Experimental `synthesis.MatchPropositions` compares several independent
  expectations against one compiled module in a single Lean process.
  Synthesis workers share the inspection executable cache.
- Added weekly stable and release candidate checks, and a native Linux
  amd64 qualification job. Native execution is pending.

## v0.3.0

- [expr](docs/expressions.md) represents Lean expressions in Go. Traverse
  binders, substitute terms and convert inspection results to expression trees.
- [proof](proof) elaborates terms, branches from saved goals and checks
  proofs in a persistent Lean process. See [verification](examples/verify)
  and [proof repair](examples/repair).
- Generated bindings support more numeric types, nested data and Lean IO.
  Regenerate bindings to use `OpenVerified` and cancellable subprocess
  calls with `OpenIsolated`. See [native calls](docs/native.md).
- Go programs can call Lean closures and pass [Go callbacks](docs/callbacks.md)
  to Lean. Direct calls still run in the caller's process.
- `replay.Project.CheckAllowed` checks proofs against an explicit axiom policy.
  `golean qualify` reports subprocess and native checks separately.
- Linux amd64 builds include platform metadata. Native execution with
  Lean 4.37.1 on Linux amd64 remains unqualified.
- The experimental [leanperf](exp/README.md#find-hidden-costs) command
  reports updates that copy and reference counts that tasks contend for
  in built Lean modules.

## v0.2.1

- Successful [kernel checks](docs/replay.md) record the Lean revision,
  local build digests and module inventory. Set `replay.Project.Revision`
  to require a pin. Ambiguous modules, missing local roots and changes
  detected during replay now fail the check.
- [Session errors](docs/inspection.md#recovering-from-session-errors)
  distinguish rejected requests, stale buffer versions and closed workers.
  Inspection workers check Lake's Lean revision at startup.
- Native initialization resolves module entry points before starting Lean.
  A failed startup preserves its cause for later Initialize and Version calls.
- Proof replay returns errors from the fresh Lean process. Proofbench
  v1.0.1 corrects fixture references without changing the obligations.
- Fuzztape challenge artifacts now use `golean.fuzztape/v1`. Earlier
  artifacts shared a schema identifier with incompatible proof traces.
- The [experimental MCP server](exp/README.md#experimental-mcp-server)
  interrupts blocked protocol pipes on cancellation and reports shutdown
  errors.

## v0.2.0

GoLean adds native binding types and experimental tools for checking Lean
projects and trying proofs. Native bindings still target Lean 4.37.1.
The root module still requires Go 1.25.

### Native bindings

- On 64-bit platforms, calls taking one to five `UInt64` arguments and
  returning `UInt64` reuse argument storage and bypass reflection.
- `NewByteArray` and `ByteArray` copy bytes between Go and Lean.
- `golean bind` supports `ByteArray`, `Option UInt64`, small single-constructor
  structures with supported scalar layouts, `Array UInt64`, `Array String`
  and selected `Except String` results. See [binding types](docs/bind-types.md)
  for the supported payloads and error handling. A Lean panic can still
  return a default value without a Go error.

### Kernel replay

The new [replay package](docs/replay.md) runs Leanchecker on built modules
and Nanoda on exported theorems. It checks that the export includes every
requested theorem. Callers select the permitted axioms and remain
responsible for checking the intended statement and build inputs.

### Experimental tools

- Compare declarations and rehearse toolchain upgrades with `leandiff`
  and `rehearse`. Build offline dependency indexes with `leanindex` and
  check fresh inspections against reviewed manifests with `verify`.
- Export structured declarations and proof terms with `leancorpus`.
  A persistent [kernel checker](docs/synthesis.md) checks batches of
  candidate terms against a fixed environment.
- Compare a compiled monomorphic theorem with an independently elaborated
  proposition using [MatchProposition](docs/synthesis.md#compare-a-theorem-with-an-independent-proposition).
  Expected terms that require fresh auxiliary declarations, such as some
  inline matches, return an error. A matching type can still have a proof
  that depends on `sorryAx`.
- Fork tactic states, test candidate lemmas and replay proof traces.
  [golean-mcp](exp/cmd/golean-mcp) exposes these tools over stdio. Use
  only trusted clients and projects. Tactics can execute project code.
  Closing a goal is provisional until replay and independent checking.
- The proof benchmark includes 22 active cases out of 100 planned.
  The optional [Fuzztape harness](exp/fuzztape) runs as a separate Go
  1.26 module.

### Test selection

Use `go test -short ./...` for a quick check. Set `GOLEAN_TEST_RELEASE`
explicitly for live project tests. See [test loops](README.md#test-loops)
for coverage and examples.

## v0.1.1

In v0.1.0, a project's own pretty-printer hooks or initializers could
change the axioms reported by a query, including hiding `sorryAx`.
Queries and sessions now load project modules as data without running
those hooks. Types that use project notation may print differently.
The exact and canonical statement hashes stay the same.

## v0.1.0

The CLI lists declarations, queries dependencies and summarizes multiple
declarations and their axioms with one import. Queries and editor sessions
can use a reviewed Lean revision without native headers, including 4.34.0.

The first experimental release calls Lean 4.37.1 exports from Go without
cgo. The checked-in bindings cover 213 functions. The golean command
checks toolchain pins, describes a built module and generates Go calls
for supported signatures. Bind rejects nullary data exports.

The same Lean 4.37.1 bindings ran on macOS arm64 and in a Linux arm64
VM, including C comparisons and Hello. Both platforms ran the compiler
and environment tests. Environment queries can reuse a compiled helper.
Set `GOLEAN_QUERY_CACHE=off` to run the script. Audit processes abort on
Lean panics. Generated wrappers document the limits of direct calls.

Linux amd64 remains experimental and unqualified. The other release
profiles support toolchain selection and separate regeneration trials.
Changing the selected toolchain cannot switch an initialized runtime.

Run only trusted projects. A library can execute native code in the Go
process. A successful import or binding check establishes no theorem
about an export's behavior.
