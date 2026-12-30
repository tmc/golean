// Package lean calls compiled Lean 4 code from Go, in process, through the
// Lean runtime in libleanshared and without cgo.
//
// Lean code is reached through C symbols: a Lean function marked
// @[export name] compiles to a C function called name. Build a Lean module
// into a shared library with
//
//	scratch=$(mktemp -d)
//	lean -c "$scratch/Foo.c" Foo.lean
//	leanc -DLEAN_EXPORTING -shared -o libfoo.dylib "$scratch/Foo.c" \
//		-L"$(lean --print-libdir)" -lleanshared -Wl,-rpath,"$(lean --print-libdir)"
//	rm "$scratch/Foo.c"
//	rmdir "$scratch"
//
// then open it, bind its functions and initialize the runtime once:
//
//	lib, err := lean.Open("./libfoo.dylib")
//	...
//	var greet func(lean.Object) lean.Object
//	err = lib.Func(&greet, "foo_greet")
//	...
//	err = lean.Initialize(lean.Module{Library: lib, Name: "Foo"})
//
// Lean manages its objects by reference counting. A function consumes
// (owns) each object argument unless its type marks it borrowed, and an
// @[export] function owns all of them; the caller owns each object result
// and releases it with [Dec]. [Inc] adds a reference to an object the
// caller passes on but keeps using.
//
// The subpackage liblean binds the functions lean.h exports. This package
// implements the lean.h inline functions those need and Go has no symbol
// for: boxing, reference counting, constructor fields, strings, arbitrary-precision
// [Nat] and [Int] conversions, fixed-width signed/float helpers, Lean closures
// ([WrapClosure], [Closure]), and Go callbacks ([NewCallback], [NewIOCallback],
// [NewExceptCallback]).
//
// # Runtime rules
//
//   - Initialize runs once per process, with every module the process will
//     use; Lean rejects module initialization afterwards.
//   - The bindings match one Lean release, liblean.HeaderRelease, and
//     Initialize refuses any other runtime.
//   - A Lean panic, such as an out-of-bounds a[i]!, prints a message and
//     returns a default value; Go sees no error. An internal Lean panic
//     exits the process. Call into Lean in process only code that cannot
//     panic or fail to terminate, or use generated OpenIsolated (or
//     subprocess packages such as proof and environment) for cancellation
//     and LEAN_ABORT_ON_PANIC=1 panic detection.
//   - Objects that only one goroutine uses at a time need no locking, as
//     single-threaded Lean objects need none in C. [WrapClosure] and
//     [NewCallback] mark wrapped closures thread-safe via liblean.MarkMt.
//   - [NewCallback], [NewIOCallback], and [NewExceptCallback] share a fixed
//     static pool of purego trampolines (1..8 arguments), recover Go panics
//     at the boundary, and require explicit [Callback.Close] to revoke and
//     release Go's reference.
//   - Goroutines call Lean from OS threads Lean did not start, without
//     lean_initialize_thread, which libleanshared exports but lean.h does
//     not declare. In v4.36.0 it only primes the allocator's per-thread
//     cache, which the allocator otherwise sets up on first use; the tests
//     exercise 16 goroutines under the race detector and Lean Task.spawn
//     callbacks from worker threads. Lean does not document this as supported.
package lean
