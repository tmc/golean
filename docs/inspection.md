# Inspecting a Lean project

Build the [Hello example](../README.md#inspect-and-verify) before running these commands.

## Querying declarations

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
external inputs. Use `environment.DecodeExpr`, `(*Declaration).TypeAST`,
and `(*Declaration).BodyAST` to bridge `Node` graphs into pure-Go
`expr.Expr` ASTs, and package `proof` when you need trusted elaboration,
`ModeKernel` vs `ModeMeta` evaluation, isolated `*Env` branches, or
interactive tactic states; see [expressions and proofs](expressions.md).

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

## Selecting tools and checking pins

The module path is `github.com/tmc/golean`. Its root package is named
`lean`. It replaces the experimental `github.com/tmc/libexp/lean` module.
The separate Lake package named `golean` in `provably-correct-go` provides
the Go semantics library.

Choose the check that matches the task.

- `toolchain.Subprocess` checks the exact project pin, installed Lean
  version, Git revision format and Lake's Lean version. For a release
  with an embedded revision, a mismatch is fatal. For other releases,
  you trust the installed toolchain. Check `tc.ReviewedRevision()` if
  your policy requires an embedded revision. See [downstream tests](projects.md).
- On unprofiled releases, environment, proof, compiler and synthesis
  operations first elaborate their own worker in an empty directory.
  This checks compatibility with the Lean APIs the worker uses. The
  actual operation can still fail, for example on an incompatible project
  import. Successful probes are cached by installation path, toolchain
  identity, Lean executable digest, worker source and probe protocol.
  On macOS and Linux the private `golean-probe` user cache (or the
  directory named by `GOLEAN_QUERY_CACHE`) shares these hints across
  processes. A writer with your permissions could forge a hint and skip
  the probe. The actual operation and its proof checks still run.
  `GOLEAN_QUERY_CACHE=off` disables both disk and memory reuse.
- `Toolchain.ToolPath` looks up a bundled executable without searching
  the caller's PATH. `golean exec` prefers bundled tools, then searches PATH
  for commands other than `lean`, `lake` and `leanc`.
- `toolchain.Project` and `Open` also check the platform profile, exact
  Lake version and header hashes. The CLI uses these for `check`,
  `bind` and `doctor dir native`. The `inspect` command retains header
  metadata when a native profile exists and uses subprocess selection
  when no native profile exists.
- Generated bindings and the native doctor probe check the runtime
  digest before loading code into the Go process.

The checked-in native bindings target **4.37.1** on macOS arm64 and Linux arm64. Each process uses one
matching runtime. Selecting another toolchain changes the subprocess
environment. It cannot retarget native code already linked into a Go binary.
For native use on another release, regenerate in a separate checkout and
rebuild. Do not load a different shared library into a running worker.

See [Maintaining the bindings](releases.md) for optional regeneration
with libgen. Only the checked-in release is used by the quick start.

| Tested on darwin/arm64 | Bound symbols | Reference counting |
|---|---:|---|
| v4.29.1 | 195 | Older shared-count rule |
| v4.35.0 | 205 | Sticky counts |
| v4.36.0 | 207 | Sticky counts |
| v4.37.0 | 213 | Sticky counts |
| v4.37.1 | 213 | Sticky counts |

The [toolchain](../toolchain) package checks exact revisions, Lake versions
and header hashes. The [lake](../lake) package constructs project commands.
[compiler.Describe](../compiler/describe.go) imports a built, trusted Lean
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

## Compiler inspection

```sh
golean doctor examples/hello native
golean inspect Hello examples/hello
```

Doctor resolves the nearest pin and checks the Lake revision and a core
elaboration. It reports `reviewed_revision` and, for an unprofiled pin,
checks the environment and proof workers. An `elaborated` result says
the script typechecked. It does not certify project code or replay proofs.
Doctor also records the library digest when available. Requesting native loading also
requires a matching binding release, header and reviewed library digest
in toolchain. A successful load does not certify an export. This guard
applies to the CLI probe and generated Open. The low-level Load API still takes a trusted path.

Inspect emits a schema 1 compiler record with the raw JSON and driver
identity. Record.Decode checks the expected root, sections and supported
IR tags. No proof is accepted by this operation. Use trusted projects because Lake can run project code.

## Editor sessions and batch workers

Use editor.Open for repeated checks of an unsaved Lean buffer. Pass a
deadline, increasing versions and an optional cursor in UTF-16 units.
Close the session when finished. For small projects, the editor hashes
sources, Lake configuration, module files and traces under the project
root before and after each check. Rebuild and reopen after changes to
external dependencies, symlinked directories or plugins.

The experimental [exp/editor](../exp/editor) runs `lake serve` with a
restricted environment on macOS and Linux. Linux requires bubblewrap.
Use trusted projects only. Both editors provide advisory diagnostics.

Use worker.RunQuiet for finite batches that require silent stderr.
A process crash, deadline, oversized output or stderr rejects the batch.
The caller checks the reply shape and modeled errors. A silent panic
returning a default value remains indistinguishable from success. Only
use qualified, trusted programs. A worker does not sandbox imports.

## Linux checks

On Lean 4.37.1 a Linux arm64 VM previously ran the shared bindings, native C
comparisons, Hello, compiler inspection and environment queries in both
script and compiled modes. See [release checks](releases.md) for
regeneration and runtime verification. The digest covers the main
`libleanshared.so` file. Other libraries and the project must be trusted.

`liblean/target_linux_amd64.go` adds Linux amd64 target metadata
(`x86_64-unknown-linux-gnu`) and cross-builds (`GOOS=linux GOARCH=amd64
CGO_ENABLED=0 go build ./...` and `go vet ./...`) pass alongside
`linux/arm64`. Native execution on `linux/amd64` has not yet been run locally.

## Recovering from session errors

Use `errors.Is` to choose the next action.

| Error | Action |
|---|---|
| `environment.ErrQuery` | Correct the request and reuse the worker. |
| `environment.ErrSessionClosed`, `environment.ErrInputsChanged` | Open a new session (or let the next request restart on module change). |
| `editor.ErrStaleVersion` | Retry with a higher buffer version. |
| `editor.ErrSessionClosed`, `editor.ErrInputsChanged` | Reopen the file. |
| `proof.ErrRejected`, `proof.ErrNotDefEq`, `proof.ErrNotComplete`, `proof.ErrHasSorry`, `proof.ErrPolicyViolation`, `proof.ErrBudgetExceeded` | Correct the request; the parent `*proof.Env` and session stay valid. |
| `proof.ErrStaleHandle`, `proof.ErrSessionClosed`, `proof.ErrInputsChanged`, `proof.ErrStaleBuild` | Restart or reopen the `proof.Session` after rebuilding if needed. |

`environment.OpenSession` and `proof.Open` bound startup with their `ctx`
argument; canceling an in-flight call terminates the worker. Close sessions
explicitly when done (all `Close()` methods are idempotent and
concurrency-safe). `editor.Open` controls the server lifetime with its `ctx`
(use `editor.OpenDetached` to bound startup only). When providing a command
to `editor.OpenCommand`, use `exec.CommandContext`. A failed exchange with
a `synthesis.Checker` requires a fresh checker. See
[concurrency and lifetimes](concurrency.md) for full details.
