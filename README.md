# golean

Go libraries and tools for working with [Lean 4](https://lean-lang.org).

| Task | Packages |
| --- | --- |
| Run commands in a pinned Lake project | [toolchain](toolchain), [lake](lake), [worker](worker) |
| Inspect declarations, dependencies and axioms | [environment](environment) |
| Recheck built modules and exported theorems | [replay](replay) |
| Inspect exported signatures, layouts and compiler IR | [compiler](compiler) |
| Check unsaved Lean source with the language server | [editor](editor) |
| Call compiled Lean functions from Go without cgo | [lean](doc.go), [liblean](liblean) |

See [kernel replay and evidence boundaries](docs/replay.md) for checking built modules.
See [corpus extraction and kernel checking](docs/synthesis.md) for proof terms,
cross-version identities and repeated conjecture checks.

See [verification manifests and offline indexes](docs/verification.md) and
[upgrade rehearsals](docs/rehearsal.md) for checking a project across changes.
See [experimental vet tools](exp/README.md) for source previews, compiled axiom checks and Go bridge checks.

**Experimental.** Use trusted projects and toolchains. Lake can run project
code with your permissions. The caller decides which statements and axioms
to accept. Go semantics, translation and proof policy belong to the projects
using these packages.

## Inspect a project

Use Go 1.25 or later and elan. Install the release in the project's
`lean-toolchain` first. For the example below use Lean 4.37.1. From this
module root, with GOBIN (by default GOPATH/bin) on PATH, run

```sh
go install ./cmd/golean
(cd examples/hello && lake build Hello)
golean doctor examples/hello
golean query examples/hello Hello
golean summary examples/hello Hello Hello.add Hello.add_zero
golean query examples/hello Hello Hello.add_zero
```

`summary` reads the built module and returns the name, defining
module, kind, pretty-printed type and transitive axioms for each declaration
in order. A missing name fails the batch. The Go equivalent is

```go
rows, err := environment.Summarize(ctx, "examples/hello", "Hello",
    "Hello.add", "Hello.add_zero")
```

Use `query` without a declaration to list names defined in the module.
With a name, it also returns expression nodes, direct dependencies and
direct users in the imported environment. Each invocation starts a Lean
process. Rebuild changed sources and imports before querying.

### What a query trusts

Environment queries and sessions first read the import graph with extensions
disabled. They then load the requested module and its project dependencies
from temporary copies containing declarations and selected metadata, without
project IR or registrations for initializers, parsers, macros, unexpanders
or delaborators. Project notation may print as its underlying type or
function. Compare structural statement hashes instead of printed text.

Trust the Lean toolchain and the packages under `.lake/packages`. Those
dependencies can still run code during import. Trust the Lake configuration
and the build process too. `lake env` can evaluate project configuration,
and `lake build` runs project code with your permissions. This filtering
does not sandbox Lake or validate arbitrary binary files.

### Provenance

Each declaration returned by `Lookup`, `Summarize`, or `Inspect` includes
`Provenance`. It records the toolchain identity, imported root module,
query script hash and project-local build digest. The defining module
can differ from the root. The digest covers relative paths and contents
of .olean files, private and server data, .ir files and Lake configuration.
Each query hashes built files before and after inspection, including those
in .lake/packages. Batch names in one Summarize call to pay that cost
once per batch. Reusing a session alone still hashes each request.
The digest excludes external packages outside the project, linked directories and
native plugins. Rebuild before querying and avoid concurrent writes.
Inspection alone establishes neither kernel replay nor axiom acceptance.

For repeated interactive queries, `environment.OpenSession` reuses the
loaded environment. Close the session when done. Switching modules or
changing local build inputs restarts the worker. Reopen after changes to
external inputs.

GoLean sets `LEAN_ABORT_ON_PANIC=1` for its query processes, persistent
sessions and compiler inspection driver. A Lean panic stops the process
and the caller receives an error. This setting does not apply to ordinary
Lake builds, `golean exec` or direct native calls.

### Query cache

On macOS and Linux, GoLean compiles its query script once per Lean
revision, platform, script and compiler command. One-shot queries and
session workers share the helper. Set `GOLEAN_QUERY_CACHE=off` to use
`lean --run` for CI, release checks or independent verification.
Compilation or cache setup failure selects the script. Once launched,
a failing query returns its error without a retry.

The default is `golean-query` inside the OS user cache. An absolute
`GOLEAN_QUERY_CACHE` path selects a dedicated directory under an existing
trusted parent. GoLean requires a user-owned directory with mode 0700
and no symlinks. It checks SHA-256 before each launch, rebuilds damaged
entries and executes a private copy. This catches accidental changes.
Anyone who can replace both the executable and its checksum can falsify
results. Use trusted toolchains and workspaces. `Provenance.QuerySHA256`
identifies the script in either mode.

## Call compiled Lean from Go

The root package uses [purego](https://github.com/ebitengine/purego)
to call `libleanshared`. The checked-in bindings cover 207 functions
generated by `github.com/tmc/libgen/cmd/gen-lean`. The CLI and library
build without a generator. The native example also needs a C toolchain.

```sh
golean check
CGO_ENABLED=0 go run ./examples/hello
# Hello, Go! Lean computed 19 + 23 = 42.
```

The example compiles the embedded Lean source into a temporary shared
library with Lean's C compiler. The Go program uses generated functions
such as `b.Add(19, 23)` and `b.Greet("Go")`. See [the example](examples/hello).
Native profiles for this release are selected by OS and architecture.

See [Native calls](docs/native.md) for a low-level example.

### Inspect and check the generated bindings

```sh
golean bind examples/hello Hello main | cmp - examples/hello/hello_gen.go
GOLEAN_TEST_HELLO=1 go test ./examples/hello ./environment
```

Bind reads direct exports from the built module. It rejects nullary
definitions because Lean emits them as data. It checks Lean types and
compiler IR for UInt8, UInt16, UInt32, UInt64, Bool, String, ByteArray and
`Option UInt64`. Byte arrays are copied to and from Go byte slices. A nil
`*uint64` represents `none`. Bind also accepts nontrivial structures with
supported scalar fields when their constructor layout is known.
[Arrays and fallible results](docs/bind-types.md) describes supported
`Array UInt64`, `Array String` and `Except String` signatures.

Use simple module names with ASCII letters and digits. Build the shared library and
regenerate the Go file from the same source. Open checks the runtime, but
cannot detect a stale export signature in your library. Initialize only
one module per process. Pass valid UTF-8 strings.

## Trust and failure modes

Only load trusted libraries built for the pinned release. Initialize
checks the release after loading and starting the runtime. The native
example has run on macOS arm64 and Linux arm64.

A Lean panic returns a default value without telling Go, an internal Lean
panic exits the process, and a call that does not terminate cannot be
interrupted. For Lean code that can fail, run it in a subprocess instead.

## Toolchains

The module path is `github.com/tmc/golean`. Its root package is named
`lean`. It replaces the experimental `github.com/tmc/libexp/lean` module.
The separate Lake package named `golean` in `provably-correct-go` provides
the Go semantics library.

Choose the check that matches the task.

- `toolchain.Subprocess` checks the project pin, Lean version, reviewed
  revision and Lake's Lean version without reading C headers. Queries,
  editor sessions and ordinary `doctor` use this path. Lean 4.34.0 has
  subprocess support only. See [downstream tests](docs/projects.md).
- `Toolchain.ToolPath` looks up a bundled executable without searching
  the caller's PATH. `golean exec` prefers bundled tools, then searches PATH
  for commands other than `lean`, `lake` and `leanc`.
- `toolchain.Project` and `Open` also check the platform profile, exact
  Lake version and header hashes. The CLI uses these for `check`,
  `inspect`, `bind` and `doctor dir native`.
- Generated bindings and the native doctor probe check the runtime
  digest before loading code into the Go process.

The checked-in native bindings target **4.37.1** on macOS arm64 and Linux arm64. Each process uses one
matching runtime. Selecting another toolchain changes the subprocess
environment. It cannot retarget native code already linked into a Go binary.
For native use on another release, regenerate in a separate checkout and
rebuild. Do not load a different shared library into a running worker.

See [Maintaining the bindings](docs/releases.md) for optional regeneration
with libgen. Only the checked-in release is used by the quick start.

| Tested on darwin/arm64 | Bound symbols | Reference counting |
|---|---:|---|
| v4.29.1 | 195 | Older shared-count rule |
| v4.35.0 | 205 | Sticky counts |
| v4.36.0 | 207 | Sticky counts |
| v4.37.0 | 213 | Sticky counts |
| v4.37.1 | 213 | Sticky counts |

The [toolchain](toolchain) package checks exact revisions, Lake versions
and header hashes. The [lake](lake) package constructs project commands.
[compiler.Describe](compiler/describe.go) imports a built, trusted Lean
module and returns its compiler metadata. The driver imports without
loading extensions or enabling initializers. It reports package `csimp`
rewrites and rejects unavailable constructor layouts. Callers
decide which declarations and axioms to accept. A successful import gives
no assurance that generated code implements the theorem.

### Sharing compiler IR with lean2go

`compiler.TranslationDriver()` returns the Lean 4.29.1 source for the
lean2go translator. It uses the same IR encoder as `compiler.Inspect`
with a separate import path. Run it under the pinned Lean installation
with Lake's search path passed as an argument. It accounts for possible
local compiler rewrites and stops before inspecting types that could run
native reductions. The translator owns preflight, axiom policy, source
checks and receipt validation. Include both the translation source and
`compiler.InspectorHash()` in receipts.

## Inspect a trusted project

From this module, point the CLI at a Lake project. Use the Hello module
built above.

```sh
golean doctor examples/hello native
golean inspect Hello examples/hello
```

Doctor resolves the nearest pin and checks the Lake revision and a core
elaboration. It records the library digest. Requesting native loading also
requires a matching binding release, header and reviewed library digest
in toolchain. A successful load does not certify an export. This guard
applies to the CLI probe and generated Open. The low-level Load API still takes a trusted path.

Inspect emits a schema 1 compiler record with the raw JSON and driver
identity. Record.Decode checks the expected root, sections and supported
IR tags. No proof is accepted by this operation. Use trusted projects because Lake can run project code.

Use editor.Open for repeated checks of an unsaved Lean buffer. Pass a
deadline, increasing versions and an optional cursor in UTF-16 units.
Close the session when finished. For small projects, the editor hashes
sources, Lake configuration, module files and traces under the project
root before and after each check. Rebuild and reopen after changes to
external dependencies, symlinked directories or plugins.

The experimental [exp/editor](exp/editor) runs `lake serve` with a
restricted environment on macOS and Linux. Linux requires bubblewrap.
Use trusted projects only. Both editors provide advisory diagnostics.

Use worker.RunQuiet for finite batches that require silent stderr.
A process crash, deadline, oversized output or stderr rejects the batch.
The caller checks the reply shape and modeled errors. A silent panic
returning a default value remains indistinguishable from success. Only
use qualified, trusted programs. A worker does not sandbox imports.

## Experimental proof tools

Run `go run ./exp/cmd/golean-mcp -root /path/to/project` to start the
stdio MCP server. Only use trusted clients and workspaces. Lean tactics,
elaborators and project code can execute with your permissions.

Use [proofstate](exp/proofstate) to try tactics on independent checkpoints,
[search](exp/search) to test lemma applicability, and [prooftrace](exp/prooftrace)
to replay a script. A closed tactic goal is provisional. Verification checks
the proof against the starting statement and axiom policy. A caller that
needs an independently specified theorem must supply its own expectation.

[proofbench](exp/proofbench) compares the file loop, warm checker and forked
search. Its 100 slots include cases on hold. [challenge](exp/challenge)
tests candidate claims against concrete examples. The optional
[Fuzztape harness](exp/fuzztape) runs separately from the root test suite.

## Test loops

Run `GOWORK=off go test -short ./...` to skip native probe builds,
C comparisons, the live language server and installed-toolchain CLI cases.

Run `GOWORK=off go test ./...` for local development. It includes native
checks when available and exercises batch mutation detection without
starting Lean workers for each case.

Set `GOLEAN_TEST_RELEASE` to enable live project tests for one installed
release. For example, run `GOLEAN_TEST_RELEASE=v4.37.1 GOWORK=off go test ./exp/proofstate -run TestLiveSession`.
The CI matrix runs the cross-version replay once per release. The MCP,
search, proof trace and proof benchmark fixtures use v4.37.1. Run the
[optional Fuzztape suite](exp/fuzztape) from its own module.

## Linux checks

On Lean 4.37.1 a Linux arm64 VM ran the shared bindings, native C
comparisons, Hello, compiler inspection and environment queries in both
script and compiled modes. See [release checks](docs/releases.md) for
regeneration and runtime verification. The digest covers the main
`libleanshared.so` file. Other libraries and the project must be trusted.
Linux amd64 remains experimental and untested with 4.37.1.
