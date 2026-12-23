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

**Experimental.** The API may change, and the bindings match one Lean
release: `Initialize` refuses any other runtime.

## Quick start

Install Lean with elan, then run from this checkout with Go 1.26 or later.

```sh
elan toolchain install leanprover/lean4:v4.36.0
CGO_ENABLED=0 go run ./examples/hello
# Hello, Go! Lean computed 19 + 23 = 42.
```

The example compiles the embedded Lean source into a temporary shared
library with Lean's C compiler. The Go program uses generated functions
such as `b.Add(19, 23)` and `b.Greet("Go")`. See [the example](examples/hello).
Native profiles for this release are selected by OS and architecture.

To try this unpublished checkout from another module, point Go at it.

```sh
go mod edit -replace=github.com/tmc/golean=/absolute/path/to/golean
go get github.com/tmc/golean@v0.0.0
```

### Inspect and regenerate

```sh
(cd examples/hello && lake build Hello)
go run ./cmd/golean query examples/hello Hello
go run ./cmd/golean query examples/hello Hello Hello.add_zero
go run ./cmd/golean bind examples/hello Hello main >hello.tmp && mv hello.tmp examples/hello/hello_gen.go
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


## Use

Export the Lean functions to call:

```lean
@[export foo_greet] def greet (s : String) : String := s!"hello, {s}"
```

Build the module into a shared library. `-DLEAN_EXPORTING` makes the
exported functions visible; leanc hides them otherwise.

```sh
lean -c Foo.c Foo.lean
leanc -DLEAN_EXPORTING -fPIC -shared -o libfoo.dylib Foo.c \
	-L"$(lean --print-libdir)" -lleanshared -Wl,-rpath,"$(lean --print-libdir)"
```

Call it from Go:

```go
lib, err := lean.Open("libfoo.dylib") // finds libleanshared via LEAN_LIB_PATH or lean on PATH
if err != nil {
	return err
}
var greet func(lean.Object) lean.Object
if err := lib.Func(&greet, "foo_greet"); err != nil {
	return err
}
if err := lean.Initialize(lean.Module{Library: lib, Name: "Foo"}); err != nil {
	return err
}
s, err := lean.NewString("go")
if err != nil {
	return err
}
r := greet(s) // consumes s
defer lean.Dec(r)
fmt.Println(lean.String(r))
```

The tests build `testdata/Probe.lean` with the toolchain on `PATH` and
cover scalars, strings, big naturals, constructors, IO results, panics,
goroutines, reference-count leaks, the C layout the object operations
assume, and running Lean's elaborator on source text.

## When not to use it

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

From this checkout, with the local elan installations and a sibling libgen
checkout, run the following commands.

```sh
go run ./cmd/golean check
go run ./cmd/golean exec v4.36.0 go test ./...
go run ./cmd/golean test v4.37.1 ../libgen
```

The last command generates twice in scratch, verifies the output and
executes the focused native tests. Use host Clang for generation. Keep
Lean's bundled compiler off the front of PATH during that step.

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

## Adding a release

1. Install the exact Lean toolchain. Run `go run ./cmd/golean add v4.37.1`
   with its release label to print a candidate JSON profile. Review the
   output before putting it in `toolchain/releases/<release>.json`.
2. Check the target, counter model, exclusions and header changes. A
   `retire` entry requires a formerly skipped declaration to be gone.
   An `unavailable` entry requires the declaration to exist in the header
   and be absent from the shared library. Never waive a missing symbol
   required by the Go object layer.
3. Run `go run ./cmd/golean test <release> ../libgen` and repeat for the
   existing profiles. Compare the actual C operation with Go at the counter
   boundary. A new counter model needs a separate implementation and tests.
4. For a persistent binding set, in a fresh checkout run the commands below.
   Review API changes before replacing an existing binding set.

```sh
release=v4.37.1
root="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---$release"
go run -C ../libgen ./cmd/gen-lean -include "$root/include" \
  -profile "$PWD/toolchain/releases/$release.json" -output "$PWD/candidate"
go run ./cmd/golean diff liblean/surface.json candidate/surface.json
```

The diff reports declarations, parameter and return types, and binding or
inline status. It does not compare inline bodies or establish ABI equivalence.
The candidate directory contains generated files only. Keep the handwritten
tests in `liblean` when actually updating the package. Run the default suite
on the selected release after regeneration. Release approval also needs
target-specific testing and review of the generated exclusions.

The initial native code came from `tmc/libexp` at `a548589a`. The Lean
driver came from `tmc/provably-correct-go` at `910d59c4`.

## Inspect a trusted project

From this module, point the CLI at a Lake project. Build the requested
module with the project's pinned toolchain first.

```sh
go run ./cmd/golean doctor "$project"
go run ./cmd/golean doctor "$project" native
go run ./cmd/golean inspect "$module" "$project"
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
has run in a Linux VM. Treat amd64 as experimental pending an end-to-end
run on amd64 hardware. The profile checks the main libleanshared file.
It assumes a trusted toolchain installation and project.

To check an installation on the target, put its bin directory on PATH
and run these required checks from the repository root.

```sh
export CGO_ENABLED=0
go run ./cmd/golean doctor . native
go run ./examples/hello
(cd examples/hello && lake build Hello)
GOLEAN_TEST_HELLO=1 go test -count=1 -timeout=15m ./...
```
