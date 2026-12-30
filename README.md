# GoLean

GoLean lets Go programs inspect [Lean 4](https://lean-lang.org) projects,
check proofs, try tactics and call compiled Lean functions without cgo.

| I want to… | Start here |
|---|---|
| [Inspect and verify](#inspect-and-verify) | Read a theorem's type, trace its axioms, build pure-Go ASTs, and replay proofs. |
| [Develop and search](#develop-and-search) | Elaborate propositions, fork isolated environments, repair proofs, or check unsaved buffers. |
| [Call Lean from Go](#call-lean-from-go) | Generate checked direct or isolated Go bindings, pass closures, and handle rich types. |

**Use trusted projects, packages and toolchains.** Lake builds, elaborators
and tactics can run code with your permissions. You decide which statements
and axioms to accept. See [API stability](docs/stability.md) before upgrading.
Packages under `exp/` are experimental.

## Install

Use Go 1.25 or later and [elan](https://github.com/leanprover/elan).

Install the CLI and put your Go binary directory on PATH.

```sh
go install github.com/tmc/golean/cmd/golean@v0.3.0
gobin=$(go env GOBIN)
export PATH="${gobin:-$(go env GOPATH)/bin}:$PATH"
```

To use the library in an existing Go module, run
`go get github.com/tmc/golean@v0.3.0`. The root package is named `lean`.

## Inspect and verify

The examples below run from the root of a GoLean checkout. Install the
version in the project's `lean-toolchain` and build before inspecting.

```sh
elan toolchain install leanprover/lean4:v4.37.1
(cd examples/hello && lake build Hello)
golean doctor examples/hello
golean summary examples/hello Hello Hello.add Hello.add_zero
```

[Hello.lean](examples/hello/Hello.lean) defines addition on two unsigned
integers and proves that adding zero leaves the first unchanged. This Go
program prints the theorem's type and the axioms it depends on transitively.
Save it outside the checkout and run `go run /path/to/main.go` from the root.

```go
package main

import (
	"context"
	"fmt"
	"log"

	"github.com/tmc/golean/environment"
)

func main() {
	rows, err := environment.Summarize(context.Background(),
		"examples/hello", "Hello", "Hello.add_zero")
	if err != nil {
		log.Fatal(err)
	}
	for _, r := range rows {
		fmt.Printf("%s : %s\naxioms: %v\n", r.Name, r.Type, r.Axioms)
	}
}
```

Pass several names to `Summarize` to share the cost of hashing built files
before and after each batch. A missing name fails the batch.
[OpenSession](environment/session.go) keeps a module loaded across requests.

- `golean query examples/hello Hello` lists declarations. Add `Hello.add_zero`
  to see expression nodes, direct dependencies and users.
- `golean inspect Hello examples/hello` reports compiler IR and export layouts.
- [Kernel replay](docs/replay.md) rechecks proofs. Inspection alone reports
  what the built files contain. Rebuild after changing sources or imports.

See [inspection](docs/inspection.md) for provenance, the query cache,
project notation and compiler integration. For pure-Go binder-aware ASTs
(`expr`) and bridges from `environment.Node`, see
[expressions and proofs](docs/expressions.md). For independent expectations,
[MatchProposition](docs/synthesis.md) compares a compiled theorem's type
with a closed proposition. Check its axioms and provenance separately.

## Develop and search

For a single statement, open a session in a trusted, built project.
The session resolves the project's Lean pin. `Prove` replays the tactics in
a fresh process and checks the proof term in an independent kernel worker.

```go
func verify(ctx context.Context, dir string) (proof.ReplayEvidence, error) {
    s, err := proof.Open(ctx, dir, proof.OpenOptions{UseCache: true})
    if err != nil {
        return proof.ReplayEvidence{}, err
    }
    defer s.Close()
    return s.Prove(ctx, "∀ n : Nat, n + 0 = n", "simp", proof.CoreAxiomPolicy())
}
```

When testing many proof candidates, use `env.CheckProofs` with a slice of
`proof.ProofRequest`. Each request pairs an elaborated proposition with a
tactic script. The session checks project contents at both ends of the
batch. Inspect each result’s `Err` for individual rejections. A batch error
discards all results. Use `VerifyReplay` for independent replay of a winning
tactic state. Changes restored between snapshots can go undetected.

| Task | Tool |
|---|---|
| Elaborate, check proofs, and isolate environments | [proof](proof) ([verify example](examples/verify), [expressions](docs/expressions.md)) |
| Retrieve lemmas, repair proofs, and replay | [proof](proof) ([repair example](examples/repair), [concurrency](docs/concurrency.md)) |
| Get diagnostics on unsaved source | [editor](editor) |
| Export proof terms or repeatedly check kernel expressions | [leancorpus and the persistent checker](docs/synthesis.md) |
| Try tactics on independent checkpoints | [proofstate](exp/proofstate) |
| Find applicable lemmas and replay a script | [search](exp/search) and [prooftrace](exp/prooftrace) |
| Compare builds and rehearse a Lean upgrade | [verification](docs/verification.md) and [rehearsal](docs/rehearsal.md) |
| Check Lean sources and Go bridges | [vet tools](exp/README.md) |

A closed tactic goal is provisional. Verify the proof against the intended
statement and axiom policy (`proof.CoreAxiomPolicy()`, which rejects
`sorryAx`). [Proofbench](exp/proofbench) compares workflows
on a partial benchmark. [Challenge](exp/challenge) and the separate
[Fuzztape module](exp/fuzztape) test claims against concrete examples.

## Call Lean from Go

With a C toolchain installed, try the [Hello program](examples/hello).
It builds a temporary shared library and calls `b.Add` and `b.Greet`.

```sh
golean check
CGO_ENABLED=0 go run ./examples/hello
# Hello, Go! Lean computed 19 + 23 = 42.
golean bind examples/hello Hello main | cmp - examples/hello/hello_gen.go
```

For arbitrary-precision `Nat`/`Int`, signed integers, floats, composable
containers, nested structures, inductive types, `IO`, `Except`,
`OpenVerified`, and subprocess calls with `OpenIsolated`, run
`CGO_ENABLED=0 go run ./examples/native`. For calling Lean closures and
passing Go callbacks to Lean (including `IO`, `Except`, and `Task.spawn`),
run `CGO_ENABLED=0 go run ./examples/callbacks`.

The [213 bound symbols](liblean/surface.json) target one runtime per
process. Regenerate bindings and rebuild the library together. A direct
call cannot be interrupted and a Lean panic can return a default value
without a Go error; use `OpenIsolated` when cancellation or panic detection
is required. See [native calls](docs/native.md),
[supported types](docs/bind-types.md), [callbacks](docs/callbacks.md), and
[concurrency and lifetimes](docs/concurrency.md).

## Compatibility

GoLean uses the exact Lean installation pinned in the project's
`lean-toolchain`. Go callers can open a proof session or query a module
without selecting a version. For releases outside the embedded profiles,
GoLean trusts the local installation and checks the requested worker
before use. Run `golean doctor .` to see the revision and probe results.
GoLean never installs or substitutes another release. Native calls still
require a matching profile and runtime.

| Use | Tested Lean versions | Platforms |
|---|---|---|
| Subprocess checks (`environment`, `compiler`, `replay`) | 4.29.1, 4.34.0, 4.36.0, 4.37.1 | macOS arm64; cross-builds verified for Linux amd64/arm64 |
| Interactive proof sessions and repair | 4.37.1 | macOS arm64 |
| Native bindings (`lean`, `bind`, callbacks, `OpenIsolated`) | 4.37.1 | macOS arm64, Linux arm64 |

`liblean/target_linux_amd64.go` adds Linux amd64 target metadata and
cross-builds (`GOOS=linux GOARCH=amd64 CGO_ENABLED=0`) and `go vet` pass;
the native Linux amd64 [qualification job](.github/workflows/axioms.yml)
is pending its first run. Run
`golean qualify` to verify installed releases and observe exact
`native_executed` vs `subprocess_passed` results. See
[stability](docs/stability.md), [release checks](docs/releases.md), and
[toolchain checks](docs/inspection.md#selecting-tools-and-checking-pins).

## Test loops

Run `GOWORK=off go test -short ./...` for fast local checks,
`GOWORK=off go test ./...` for the default suite, or
`GOWORK=off go run ./cmd/golean qualify -native -json` to qualify installed
Lean releases. See [release checks](docs/releases.md) for live Lean tests
and regeneration.

## License

GoLean uses [BSD-3-Clause](LICENSE). See [NOTICE](NOTICE) for attribution
and [Lean’s Apache 2.0 license](LICENSES/Lean.txt) for the translated header code.
