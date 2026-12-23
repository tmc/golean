# golean

Calls compiled [Lean 4](https://lean-lang.org) code from Go, in process,
through the Lean runtime in `libleanshared`, via
[purego](https://github.com/ebitengine/purego) and without cgo.

- `github.com/tmc/golean` — runtime start-up, opening Lean shared
  libraries, and the object operations lean.h implements inline: boxing,
  reference counting, constructor fields, strings and IO results.
- `github.com/tmc/golean/liblean` — generated bindings for the 207
  functions selected from headers pinned at Lean `v4.36.0` by
  `github.com/tmc/libgen/cmd/gen-lean`.

**Experimental.** The API may change. Only load trusted libraries built
for the pinned release. `Initialize` checks the release after loading
and starting the runtime. The native example has run on macOS arm64 and
Linux arm64. Linux amd64 is experimental and unqualified.

## Install

Use Go 1.26 or later, elan and a C toolchain. Install Lean 4.36.0 with
elan if needed. From the module root,
check the pinned Lean release and install the CLI. Put GOBIN (by default
GOPATH/bin) on PATH. The CLI and library build without a generator.

```sh
lean --version
go install ./cmd/golean
golean check
```

## Quick start

```sh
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
(cd examples/hello && lake build Hello)
golean query examples/hello Hello
golean query examples/hello Hello Hello.add_zero
golean bind examples/hello Hello main | cmp - examples/hello/hello_gen.go
GOLEAN_TEST_HELLO=1 go test ./examples/hello ./environment
```

Query lists definitions in the module or describes one visible declaration.
The JSON includes expression nodes, direct dependencies, direct users in
the imported environment and transitive axioms. Each invocation starts a
Lean process. Only inspect trusted projects. Import runs initializers.

Bind reads direct exports from the built module. It checks Lean types and
compiler IR for UInt8, UInt16, UInt32, UInt64, Bool and String. Use simple
module names with ASCII letters and digits. Build the shared library and
regenerate the Go file from the same source. Open checks the runtime, but
cannot detect a stale export signature in your library. Initialize only
one module per process. Pass valid UTF-8 strings.

## Trust and failure modes

A Lean panic returns a default value without telling Go, an internal Lean
panic exits the process, and a call that does not terminate cannot be
interrupted. For Lean code that can fail, run it in a subprocess instead.

## Toolchains

The module path is `github.com/tmc/golean`. Its root package is named
`lean`. It replaces the experimental `github.com/tmc/libexp/lean` module.
The separate Lake package named `golean` in `provably-correct-go` provides
the Go semantics library.

The checked-in native bindings target **4.36.0**. Each process uses one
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

## Inspect a trusted project

From this module, point the CLI at a Lake project. Use the Hello module
built above.

```sh
golean doctor examples/hello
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
Close the session when finished. A local Lean or project file change
invalidates the session. Rebuild and reopen on external dependency or
plugin changes. These diagnostics have no receipt or release authority.

Use worker.RunQuiet for finite batches that require silent stderr.
A process crash, deadline, oversized output or stderr rejects the batch.
The caller checks the reply shape and modeled errors. A silent panic
returning a default value remains indistinguishable from success. Only
use qualified, trusted programs. A worker does not sandbox imports.

## Linux checks

Lean v4.36.0 has Linux arm64 and amd64 profiles. The arm64 example
has run in a Linux VM. Linux amd64 is experimental and unqualified
pending an end-to-end run on amd64 hardware. The profile checks the main libleanshared file.
It assumes a trusted toolchain installation and project.
