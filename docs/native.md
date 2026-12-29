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

The tests build `testdata/Probe.lean` with the toolchain on `PATH` and
cover scalars, strings, big naturals, constructors, IO results, panics,
goroutines, reference-count leaks, the C layout the object operations
assume, and running Lean's elaborator on source text.

## Generating Go bindings

Build the [Hello module](../README.md#inspect-and-verify) first.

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
[Arrays and fallible results](bind-types.md) describes supported
`Array UInt64`, `Array String` and `Except String` signatures.

Use simple module names with ASCII letters and digits. Build the shared library and
regenerate the Go file from the same source. Open checks the runtime, but
cannot detect a stale export signature in your library. Initialize only
one module per process. Pass valid UTF-8 strings.

### Trust and failure modes

Only load trusted libraries built for the pinned release. Initialize
checks the release after loading and starting the runtime. The native
example has run on macOS arm64 and Linux arm64.

A Lean panic returns a default value without telling Go, an internal Lean
panic exits the process, and a call that does not terminate cannot be
interrupted. For Lean code that can fail, run it in a subprocess instead.

### Startup failures

GoLean resolves every module initializer before starting the runtime.
Correct invalid bindings and try again. Once Lean startup has begun, an
error is terminal for the process. Both Initialize and Version retain
that failure. ErrInitialized means a previous initialization succeeded.
Use a fresh process to recover from failed startup. Keep loaded libraries
alive for as long as bound functions can run.
