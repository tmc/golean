# Bidirectional callbacks and closures

Package `lean` supports calling Lean closures from Go (`*lean.Closure`) and
passing Go functions to Lean as closures (`*lean.Callback`), without cgo.

## Calling Lean closures from Go (`*lean.Closure`)

Wrap a Lean closure object (`TagClosure`) using `lean.WrapClosure`:

```go
rawClosure, err := lean.IOResult(makeMultiplier(lean.Box(6)))
if err != nil {
	return err
}
defer lean.Dec(rawClosure)

mult, err := lean.WrapClosure(rawClosure)
if err != nil {
	return err
}
defer mult.Close()

prod, err := mult.Call(lean.Box(7))
if err != nil {
	return err
}
fmt.Println(lean.Unbox(prod)) // 42
```

Rules for `*lean.Closure`:

- `WrapClosure(o)` validates `o != 0`, `!IsScalar(o)`, and `Tag(o) == TagClosure`,
  marks `o` thread-safe with `liblean.MarkMt`, and retains a reference with
  `Inc(o)` (the caller keeps its own reference to `o`).
- `Arity()` and `NumFixed()` report the closure's total arity and already
  captured argument count.
- `Call(args ...Object)`:
  - Validates `len(args) > 0`, non-nil arguments, and an unclosed closure
    **before** consuming `args`. On pre-call validation error (including
    `ErrClosureClosed`), the caller retains ownership of `args`.
  - Dispatches `1..16` arguments via `liblean.Apply1..16` and `>16` arguments
    via `liblean.ApplyN` (with `runtime.KeepAlive(args)`).
  - Once dispatched, `args` are consumed and the caller owns the returned
    `Object` (which may itself be another closure on partial application).
- `Close()` is idempotent and releases Go's retained reference via `Dec`.

## Passing Go callbacks to Lean (`*lean.Callback`)

Three constructors create Lean-callable closures from Go functions:

| Constructor | Lean type | Arity range | Error / panic mapping to Lean |
|---|---|---|---|
| `lean.NewCallback(fn, arity)` | Pure `A1 → ... → Ak → R` | `1..8` | Records error/panic on `cb.Err()`; returns `Box(0)` |
| `lean.NewIOCallback(fn, arity)` | `A1 → ... → Ak → IO R` | `0..7` | Records panic on `cb.Err()`; returns `IO.Error.userError` (`IOResult` / `try ... catch`) |
| `lean.NewExceptCallback(fn, arity)` | `A1 → ... → Ak → Except String R` | `1..8` | Records panic on `cb.Err()`; returns `Except.error msg` |

### Fixed trampoline pool

`purego.NewCallback` allocates from a finite per-process pool of static native
trampolines (~2000 slots). GoLean allocates **one static trampoline per arity
(`1..8`)** once via `sync.Once`, encoding `(callbackID, kind)` in a fixed
closure slot via `AllocClosure(..., uint32(leanArity+1), 1)` and
`ClosureSet(c, 0, Box(id))`. Creating and closing thousands of `*lean.Callback`
values does not leak `purego` callback slots.

### Explicit lifetime (`Closure()` and `Close()`)

- `cb.Closure()` returns an owned `Inc`ed `Object` to pass to a Lean function (or
  release with `Dec` if the Lean call is skipped).
- `cb.Close()` is idempotent: it removes `cb` from the active callback registry
  and drops Go's reference (`Dec`).
- **Closed-callback safety**: If Lean still holds and invokes a closure after
  `cb.Close()`, the trampoline detects revocation, drops incoming arguments with
  `Dec`, never invokes `fn`, and returns a valid Lean object (`Box(0)` for pure,
  `IO.Error.userError` for `IO`, `Except.error` for `Except`)—never raw `0`.

### Argument ownership inside `fn`

Arguments `args` delivered to `fn` are **borrowed** for the duration of the
callback invocation:

- The trampoline calls `Dec` on every incoming argument after `fn` returns or
  panics (so `fn` must not `Dec` its arguments).
- If `fn` returns or stores an incoming argument beyond the call, `fn` must
  call `lean.Inc(arg)` first.
- For `NewIOCallback`, Lean passes `IO.RealWorld` (`Box(0)`) as the trailing
  argument; the trampoline strips it so `fn` receives only the `0..7` user
  arguments.
- `fn` must return an owned `Object` (a non-zero `Object` or `0` on error,
  which the trampoline maps to `Box(0)` or an error result).

### Foreign OS threads and panic recovery

- `newCallback` marks every callback closure thread-safe with `liblean.MarkMt`.
- When Lean spawns parallel tasks (`Task.spawn`), Lean C++ worker threads
  invoke the `purego` trampoline directly. `purego.NewCallback` safely enters
  the Go runtime from foreign threads.
- Go panics inside `fn` are recovered at the trampoline boundary, stored on
  `cb.Err()`, and converted to safe Lean return values (`Box(0)` / `IO.Error` /
  `Except.error`) without unwinding across the C/Lean FFI boundary.

See `examples/callbacks` and `callbacks_test.go` / `closure_test.go` for full
end-to-end demonstrations including `List.map`, `IO`, `Except String`, 20-arg
`ApplyN`, and `Task.spawn`.

## Platform status (including Linux amd64)

- **`darwin/arm64`**: Native closures, callbacks, `Task.spawn`, `Apply1..16`,
  and `ApplyN` tests execute and pass against Lean `v4.37.1`.
- **`linux/arm64`**: Cross-builds (`GOOS=linux GOARCH=arm64 CGO_ENABLED=0`) are
  verified; `liblean/target_linux_arm64.go` matches the Linux arm64 target
  triple.
- **`linux/amd64`**: `liblean/target_linux_amd64.go` sets the Linux amd64 target
  triple (`x86_64-unknown-linux-gnu`) and `GOOS=linux GOARCH=amd64 CGO_ENABLED=0`
  builds and passes `go vet`. Native execution of Lean `v4.37.1` callbacks and
  closures on `linux/amd64` has **not yet been run locally**.
