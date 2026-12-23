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
