# Concurrency, ownership, and lifetimes

GoLean spans two distinct execution models: in-process FFI into
`libleanshared` (package `lean`, `liblean`, and `golean bind` outputs) and
persistent or one-shot Lean subprocess workers (`environment`, `editor`,
`proof`, `replay`, `worker`). Each model enforces strict ownership, thread,
context, and invalidation rules.

## In-process Lean runtime (`lean`)

### Process-wide initialization

- `lean.Load` opens `libleanshared` (`LEAN_LIB_PATH` or `lean --print-libdir`).
- `lean.Initialize(mods ...lean.Module)` resolves every module initializer
  before mutating runtime state, then initializes the Lean runtime, `Init`, all
  supplied modules, `IoMarkEndInitialization`, and Lean's task manager.
- `Initialize` succeeds **at most once per process**. A second call returns
  `lean.ErrInitialized`. Any failure after startup begins is terminal for the
  process and is retained by subsequent `Initialize` and `Version` calls.

### Object ownership and reference counting

Lean manages heap values by reference counting (`Inc` / `Dec`):

- **Scalars vs heap objects**: `lean.IsScalar(o)` is true for boxed scalars
  (`o&1 == 1`, values up to `2^63-1` via `Box`/`Unbox`). `Inc` and `Dec` are
  no-ops on scalars.
- **Calling conventions**: Unless documented as borrowed (for example `String`,
  `ByteArray`, `Nat`, `Int`, `Tag`, `Field`), functions consume owned object
  arguments and return an owned `Object` that the caller must eventually pass
  on or release with `Dec`.
- **Single-threaded vs multi-threaded (`MarkMt`)**: Unmarked Lean heap objects
  use non-atomic reference count increments/decrements (`r > 0`). Do not share
  an unmarked object concurrently across goroutines without synchronization.
  `liblean.MarkMt` switches an object and its reachable subgraph to atomic
  negative reference counts (`rcSticky` sticky counts on `v4.37.1`).
- **Foreign OS threads**: Goroutines may migrate across OS threads, and Lean
  `Task.spawn` runs closures on Lean C++ worker threads. `purego.NewCallback`
  safely enters the Go runtime from foreign threads, and `WrapClosure` /
  `NewCallback` mark wrapped closures thread-safe with `liblean.MarkMt`.

### Closures and callbacks (`Closure`, `Callback`)

- **`*lean.Closure`**: `WrapClosure(o)` borrows `o`, marks it multi-threaded via
  `liblean.MarkMt`, and retains a reference released by `Close()`. `Call(args...)`
  is safe for concurrent use. If pre-call validation fails (`len(args) == 0`,
  nil argument, or `ErrClosureClosed`), `args` are **not** consumed and the
  caller keeps ownership. Once `Apply1..16` or `ApplyN` is invoked, `args` are
  consumed and the returned `Object` is owned by the caller.
- **`*lean.Callback`**: Backed by a fixed static pool of `purego.NewCallback`
  trampolines (`1..8` args; no per-callback slot leak). `Closure()` returns an
  owned reference to pass to Lean. `Close()` is idempotent, marks the callback
  revoked, and drops Go's reference. See [callbacks](callbacks.md) for trampoline
  argument cleanup and panic recovery.

## Generated bindings: direct vs verified vs isolated

`golean bind` generates three ways to open a compiled Lean module:

| Entry point | Checks before load | Cancellation | Lean panic behavior |
|---|---|---|---|
| `Open(ctx, libPath)` | `HeaderCommit`, runtime SHA-256, `GeneratedABIDigest`, symbol resolution | Cannot cancel in-flight calls | `a[i]!` logs and returns a default value without Go error; internal panic aborts process |
| `OpenVerified(ctx, libPath, projectDir)` | All `Open` checks plus `VerifyLibrary` (`compiler.Inspect` manifest match and `.lean`/`.olean`/lib timestamps) | Cannot cancel in-flight calls | Same as `Open` |
| `OpenIsolated(ctx, libPath, opts...)` | Launches child worker with `LEAN_ABORT_ON_PANIC=1`, nonce handshake, and `GeneratedABIDigest` check | Context cancellation kills the child process group (`SIGKILL`) and returns `ctx.Err()` | Aborts child worker and returns `*lean.IsolatedCallError` with `Symbol`, `ExitCode`, and `Stderr` |

### `OpenIsolated` wiring

`OpenIsolated` does **not** hijack `init()`. The host binary either invokes
`ServeIsolatedIfRequested()` at the start of `main()` / `TestMain(m)` or passes
`WithWorkerBinary` / `WithWorkerCommand` to a helper binary that calls
`ServeIsolated`. Re-exec checks `GOLEAN_ISOLATED_DEPTH` and a per-session
`GOLEAN_ISOLATED_NONCE` handshake immediately to fail cleanly instead of
recursing if the executable is not wired. `IsolatedBindings.Close()` is
idempotent and safe to call concurrently.

## Subprocess sessions (`environment`, `editor`, `proof`)

All session types serialize requests internally with a mutex and isolate child
processes in their own process group (`Setpgid: true` on Unix). All `Close()`
methods are idempotent and safe to call concurrently.

### Context semantics: startup vs lifetime

| Constructor | `ctx` lifetime scope |
|---|---|
| `environment.OpenSession(ctx, tc, root)` | Bounds startup and initial `Ping` only; canceling `ctx` later does not close the session. Canceling an in-flight call kills the worker and closes the session (`ErrSessionClosed`). |
| `proof.Open(ctx, dir, opts)` | Bounds toolchain checks and worker startup only; canceling `ctx` later does not close the session. Per-call `ctx` and `Budget.Timeout` bound individual RPCs. |
| `editor.Open(ctx, file)` | Controls the **entire server lifetime** via `exec.CommandContext` (preserved for backwards compatibility). |
| `editor.OpenDetached(ctx, file)` | Bounds server startup and LSP `initialize`/`initialized` only. |
| `editor.OpenCommand(file, cmd)` | Caller owns lifetime via `cmd` (use `exec.CommandContext`). |

### Handle lifetimes and invalidation in `proof`

- **`*proof.Session`**: `Restart(ctx)` stops active workers, bumps the session
  generation, refreshes the input `Binding`, and invalidates every prior `*Env`,
  `*ElaboratedProp`, and `StateID`. `Close()` invalidates all handles and cleans
  up temporary directories.
- **`*proof.Env`**: `Session.Root()` returns the base imported environment
  (cannot be released). `Fork`, `AddDecl`, and `DefineTheorem` return **new**
  copy-on-write `*Env` handles without mutating the parent or sibling branches.
  `Release(ctx)` retires a non-root branch so future calls on it return
  `ErrStaleHandle`.
- **`*proof.ElaboratedProp`**: Bound to the exact originating `*Session`,
  generation, and `*Env` passed to `Elaborate`. Passing it to another session, a
  different `*Env`, or a released `*Env` returns `ErrStaleHandle` (or
  `ErrSessionClosed`).
- **`proof.StateID`**: Bound to its originating `Session` and generation.
  `ForkState` creates an independent handle; `ReleaseState` retires handles so
  further use returns `ErrStaleHandle`.
- **On-disk freshness**: `environment.Session`, `editor.Session`, and
  `proof.Session` hash project inputs (`.olean`, `.olean.server`,
  `.olean.private`, `.lean`, `.trace`, Lake config). If files change on disk:
  - `environment.Session` restarts its worker on module/digest changes for the
    next request, or returns `ErrInputsChanged` if inputs mutate mid-exchange.
  - `editor.Session` returns `ErrInputsChanged` and closes the session.
  - `proof.Session` invalidates handles and returns `ErrInputsChanged` or
    `ErrStaleBuild` (recover by rebuilding/reopening or calling `Restart`).

## Error taxonomy

Use `errors.Is` to distinguish **request rejections** (worker and parent
handles remain valid and reusable) from **infrastructure or invalidation errors**
(handle or session cannot continue without release/reopen/restart).

| Package | Request rejections (parent state intact) | Infrastructure / invalidation errors |
|---|---|---|
| `proof` | `ErrRejected`, `ErrNotDefEq`, `ErrNotComplete`, `ErrHasSorry`, `ErrPolicyViolation`, `ErrBudgetExceeded` | `ErrSessionClosed`, `ErrStaleHandle`, `ErrInputsChanged`, `ErrStaleBuild` |
| `environment` | `ErrQuery` | `ErrSessionClosed`, `ErrInputsChanged` |
| `editor` | `ErrStaleVersion` | `ErrSessionClosed`, `ErrInputsChanged` |
| `lean` / bind | `*lean.Error`, `*ExceptError[E]` | `ErrInitialized`, `ErrClosureClosed`, `ErrCallbackClosed`, `ErrSignatureMismatch`, `ErrStaleLibrary`, `*lean.IsolatedCallError` |
