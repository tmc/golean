# Stability and compatibility

This document classifies GoLean packages, records compatibility rules, and states
the current Lean version and platform test matrix. GoLean has not cut a `v1.0.0`
release; public packages below are on the v1 API track, while `exp/` packages
remain experimental.

## Package classification

### Public v1-track packages

| Package | Role |
|---|---|
| `github.com/tmc/golean` (`lean`) | In-process runtime loading, object/value conversions, closures, and Go callbacks |
| `github.com/tmc/golean/expr` | Pure-Go binder-aware AST (`Expr`, `Decl`, `Level`, `Name`), DAG traversal, substitution, and hashing |
| `github.com/tmc/golean/environment` | Data-only module inspection (`loadExts := false`), persistent `Session`, and `Node` to `expr.Expr` bridges |
| `github.com/tmc/golean/editor` | Persistent Lean language server (`lean --server`) sessions for unsaved buffers |
| `github.com/tmc/golean/proof` | Interactive elaboration, kernel/Meta evaluation, isolated `*Env` branches, tactic states, lemma retrieval, and replay |
| `github.com/tmc/golean/replay` | Independent kernel checking (`leanchecker` and `nanoda_bin`) with policy enforcement |
| `github.com/tmc/golean/lake` | Lake project discovery, build orchestration, source/artifact digests, and diagnostics |
| `github.com/tmc/golean/toolchain` | Toolchain discovery, pin checks (`lean-toolchain`), and runtime SHA-256 verification |
| `github.com/tmc/golean/worker` | Bounded subprocess runner with process-group isolation and output caps |
| `github.com/tmc/golean/compiler` | Compiler IR inspection (`compiler.Inspect`, `Record`, `Description`) |
| `github.com/tmc/golean/liblean` | Generated purego bindings to `libleanshared` for a single pinned Lean release |
| `github.com/tmc/golean/cmd/golean` | CLI for `doctor`, `bind`, `query`, `summary`, `inspect`, `check`, `add`, `diff`, `exec`, `preview`, `test`, and `qualify` |

Public v1-track packages must not import any `exp/` package. `expr` imports the
Go standard library only.

### Experimental packages (`exp/`)

Packages under `exp/` can change signature, behavior, or layout without notice
and are excluded from v1 compatibility guarantees:

- Proof search, state, and trace tooling: `exp/proofstate`, `exp/prooftrace`,
  `exp/search`, `exp/synthesis`, `exp/editor`
- Benchmarking, validation, and MCP server: `exp/challenge`, `exp/proofbench`,
  `exp/fuzztape` (separate Go module), `exp/cmd/*` (`golean-mcp`, `goleanvet`,
  `leancorpus`, `leandiff`, `leanindex`, `leanvet`, `rehearse`, `verify`)
- Experimental internals: `exp/internal/*` (`axioms`, `batchinspect`,
  `goleanvet`, `leandiff`, `leanindex`, `leanlex`, `leanvet`, `mcp`, `rehearse`,
  `vet`)

### Internal packages (`internal/`)

Packages under `internal/` (`internal/bind`, `internal/buildinput`,
`internal/leanprobe`, `internal/leanquery`, `internal/proofworker`) are private implementation details
enforced by the Go compiler.

## Compatibility contract

1. **Go toolchain**: Go `1.25.0` or later (`CGO_ENABLED=0` supported for all
   packages, including native runtime loading via `purego`).
2. **One Lean native runtime per process**: `liblean` targets a single pinned
   Lean release (`liblean.HeaderRelease`, currently `v4.37.1` at commit
   `6be762c4573d467cf3159beda61a8e74cc269a36`). `lean.Initialize` verifies the
   loaded shared library version and refuses mismatched runtimes; it runs at
   most once per process.
3. **Generated bindings ABI pinning**: `golean bind` embeds
   `GeneratedABIDigest` and `GeneratedSignatureManifest`. `OpenVerified` and
   `OpenIsolated` verify symbols, ABI digests, and `.olean`/`.lean` freshness
   before invoking Lean exports, returning `ErrSignatureMismatch` or
   `ErrStaleLibrary` on drift. See [native calls](native.md).
4. **Subprocess vs native portability**: `toolchain.Subprocess`, `environment`,
   `editor`, `proof`, `compiler`, and `replay` select the Lean version from the
   target project's `lean-toolchain` and run across multiple Lean releases in
   subprocesses without matching `liblean.HeaderRelease`.
5. **Untrusted code boundary**: Lake builds, Lean elaborators, tactics, `ModeMeta`,
   and native shared libraries execute code with caller permissions. Data-only
   environment inspection (`environment`, `proof.ModeKernel` replay with
   `loadExts := false`, and `replay`) still requires a trusted toolchain and
   workspace. See [concurrency and lifetimes](concurrency.md) and
   [expressions and proofs](expressions.md).

## Lean version and platform matrix

| Capability | Lean versions | Platform status |
|---|---|---|
| Native runtime (`lean`, `liblean`, `bind`, callbacks) | `v4.37.1` | Tested on `darwin/arm64` and `linux/arm64`. Cross-built for `linux/amd64`. |
| Subprocess checks (`environment`, `compiler`, `replay`, `toolchain`) | `v4.29.1`, `v4.34.0`, `v4.36.0`, `v4.37.1` | Subprocess checks run against installed toolchains on `darwin/arm64`; cross-platform Go builds and `go vet` verified for `linux/amd64` and `linux/arm64`. |
| Interactive proof sessions and repair | `v4.37.1` | Tested on `darwin/arm64`. |
| Isolated generated calls (`OpenIsolated`) | `v4.37.1` | Tested on `darwin/arm64` and `linux/arm64` with `LEAN_ABORT_ON_PANIC=1` in child workers. Cross-built for `linux/amd64`. |

`v4.34.0` is subprocess-only (`toolchain/releases/v4.34.0-subprocess.json`).
Runtime SHA-256 profiles exist in `toolchain/` for `v4.37.1` (`darwin-arm64`,
`linux-arm64`, `linux-amd64`) and `v4.36.0` (`darwin-arm64`, `linux-arm64`,
`linux-amd64`). On `linux/amd64`, the `v4.37.1` archive digest, header diffs,
runtime SHA-256, and 213 exported ELF symbols are verified, and native
execution is gated by `scripts/qualify-linux-amd64.sh` and the
`linux-amd64-native` CI job (pending first native `x86_64` runner execution).
Use `golean qualify` to verify installed toolchains and observe exact
`native_executed` vs `subprocess_passed` status without extrapolating across
untested platforms.
