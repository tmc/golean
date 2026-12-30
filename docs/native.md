# Native calls

Save the following as Foo.lean on macOS.

```lean
@[export foo_greet] def greet (s : String) : String := s!"hello, {s}"
```

Build the module into a shared library. `-DLEAN_EXPORTING` makes the
exported functions visible; leanc hides them otherwise.

```sh
scratch=$(mktemp -d)
lean -c "$scratch/Foo.c" Foo.lean
leanc -DLEAN_EXPORTING -fPIC -shared -o libfoo.dylib "$scratch/Foo.c" \
	-L"$(lean --print-libdir)" -lleanshared -Wl,-rpath,"$(lean --print-libdir)"
rm "$scratch/Foo.c"
rmdir "$scratch"
```

Call it from Go:

```go
lib, err := lean.Open("./libfoo.dylib") // finds libleanshared via LEAN_LIB_PATH or lean on PATH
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

The tests build `testdata/Probe.lean` and `testdata/Callback.lean` with the
toolchain on `PATH` and cover scalars, strings, big naturals and integers
(`NewNat`/`Nat`, `NewInt`/`Int`), signed fixed-width integers (`BoxInt8`..`BoxInt64`),
floats (`BoxFloat`, `BoxFloat32`), constructors, IO results, panics, closures,
callbacks (including `Task.spawn` and `ApplyN`), goroutines, reference-count
leaks, the C layout the object operations assume, and running Lean's elaborator
on source text. See [callbacks](callbacks.md) and
[concurrency and lifetimes](concurrency.md).

## Generating Go bindings

Build the [Hello module](../README.md#inspect-and-verify) first.

```sh
golean bind examples/hello Hello main | cmp - examples/hello/hello_gen.go
GOLEAN_TEST_HELLO=1 go test ./examples/hello ./environment
```

Bind reads direct exports from the built module. It rejects nullary
non-`IO` definitions because Lean emits them as data. It checks Lean types
and compiler IR for primitive scalars (`UInt8`..`UInt64`, `Int8`..`Int64`,
`Bool`, `Float`, `Float32`), `String`, `ByteArray`, arbitrary-precision
`Nat` and `Int`, composable containers (`Option`, `Array`, `List`, `Prod`,
`Sum`), nested non-trivial `structure` types, pure enums, non-parameterized
non-indexed `inductive` types, `Except` results, and `IO` results.
See [supported types](bind-types.md) and [the native example](../examples/native).

Use simple module names with ASCII letters and digits. Build the shared
library and regenerate the Go file from the same source. Generated code
embeds `GeneratedABIDigest` and `GeneratedSignatureManifest` and provides
three ways to open a module:

- `Open(ctx, libPath)` checks `liblean.HeaderCommit`, the runtime SHA-256,
  symbol resolution, and `_golean_abi_<Module>` (when exported) before calling
  `lean.Initialize`.
- `OpenVerified(ctx, libPath, projectDir)` runs `VerifyLibrary` first,
  re-inspecting `projectDir` via `compiler.Inspect`, comparing
  `GeneratedSignatureManifest`, checking symbols, and verifying that `libPath`
  is not older than `.lean` sources or `.olean` build outputs. Drift returns
  `ErrSignatureMismatch` or `ErrStaleLibrary` before `lean.Initialize`.
- `OpenIsolated(ctx, libPath, opts...)` runs generated exports in an isolated
  child worker process with `LEAN_ABORT_ON_PANIC=1`. Context cancellation
  kills the child process group and returns `ctx.Err()`. A Lean panic aborts
  the worker and returns `*lean.IsolatedCallError`. Call
  `ServeIsolatedIfRequested()` explicitly in `main()` or `TestMain`, or supply
  `WithWorkerBinary` / `WithWorkerCommand`.

### Trust and failure modes

Only load trusted libraries built for the pinned release. Initialize
checks the release after loading and starting the runtime. Native execution
has been run on `darwin/arm64` and previously focused-checked on `linux/arm64`.
`liblean/target_linux_amd64.go` adds Linux amd64 target metadata and
cross-builds cleanly, while native execution on `linux/amd64` has not yet
been run locally.

In direct mode (`Open` / `OpenVerified`), a Lean panic returns a default
value without telling Go, an internal Lean panic exits the process, and a
call that does not terminate cannot be interrupted. For Lean code that can
panic or block, use `OpenIsolated` or run it in a subprocess instead.

### Startup failures

GoLean resolves every module initializer before starting the runtime.
Correct invalid bindings and try again. Once Lean startup has begun, an
error is terminal for the process. Both Initialize and Version retain
that failure. ErrInitialized means a previous initialization succeeded.
Use a fresh process to recover from failed startup. Keep loaded libraries
alive for as long as bound functions can run.
