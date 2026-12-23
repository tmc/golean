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

## Use

Export the Lean functions to call:

```lean
@[export foo_greet] def greet (s : String) : String := s!"hello, {s}"
```

Build the module into a shared library. `-DLEAN_EXPORTING` makes the
exported functions visible; leanc hides them otherwise.

```sh
lean -c Foo.c Foo.lean
leanc -DLEAN_EXPORTING -shared -o libfoo.dylib Foo.c \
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
module and returns its compiler metadata. Import runs initializers. Callers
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
