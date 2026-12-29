# GoLean

GoLean lets Go programs inspect [Lean 4](https://lean-lang.org) projects,
check proofs, try tactics and call compiled Lean functions without cgo.

| I want to… | Start here |
|---|---|
| [Inspect and verify](#inspect-and-verify) | Read a theorem's type, trace its axioms and replay proofs. |
| [Develop and search](#develop-and-search) | Check many candidates in one process or branch from a proof state. |
| [Call Lean from Go](#call-lean-from-go) | Generate Go bindings for Lean exports. |

**Use trusted projects, packages and toolchains.** Lake builds, elaborators
and tactics can run code with your permissions. You decide which statements
and axioms to accept. The APIs are experimental.

## Install

Use Go 1.25 or later and [elan](https://github.com/leanprover/elan).
For a private checkout, first configure Git access to the repository and run
`export GOPRIVATE="${GOPRIVATE:+$GOPRIVATE,}github.com/tmc/golean"`.

Install the CLI and put your Go binary directory on PATH.

```sh
go install github.com/tmc/golean/cmd/golean@v0.2.0
gobin=$(go env GOBIN)
export PATH="${gobin:-$(go env GOPATH)/bin}:$PATH"
```

To use the library in an existing Go module, run
`go get github.com/tmc/golean@v0.2.0`. The root package is named `lean`.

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
project notation and compiler integration. For independent expectations,
[MatchProposition](docs/synthesis.md) compares a compiled theorem's type
with a closed proposition. Check its axioms and provenance separately.

## Develop and search

| Task | Tool |
|---|---|
| Get diagnostics on unsaved source | [editor](editor) |
| Export proof terms or repeatedly check kernel expressions | [leancorpus and the persistent checker](docs/synthesis.md) |
| Try tactics on independent checkpoints | [proofstate](exp/proofstate) |
| Find applicable lemmas and replay a script | [search](exp/search) and [prooftrace](exp/prooftrace) |
| Compare builds and rehearse a Lean upgrade | [verification](docs/verification.md) and [rehearsal](docs/rehearsal.md) |
| Check Lean sources and Go bridges | [vet tools](exp/README.md) |

For a trusted agent client, start the experimental stdio MCP server from
the GoLean checkout with an absolute path to a built project.

```sh
go run ./exp/cmd/golean-mcp -root "$PWD/examples/hello"
```

A closed tactic goal is provisional. Verify the proof against the intended
statement and axiom policy. [Proofbench](exp/proofbench) compares workflows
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

The [213 bound symbols](liblean/surface.json) target one runtime per
process. Regenerate bindings and rebuild the library together. A direct
call cannot be interrupted and a Lean panic can return a default value
without a Go error. See [native calls](docs/native.md) and
[supported types](docs/bind-types.md).

## Compatibility

| Use | Tested Lean versions | Platforms |
|---|---|---|
| Subprocess CI | 4.29.1, 4.34.0, 4.36.0, 4.37.1 | macOS arm64 |
| Native bindings | 4.37.1 | macOS arm64, Linux arm64 |

Linux arm64 also passed [focused query and compiler checks](docs/inspection.md#linux-checks).
Linux amd64 remains experimental. See [toolchain checks](docs/inspection.md#selecting-tools-and-checking-pins)
for the difference between project pins and native profiles.

## Test loops

Run `GOWORK=off go test -short ./...` for fast local checks or
`GOWORK=off go test ./...` for the default suite. See
[release checks](docs/releases.md) for live Lean tests and regeneration.

## License

GoLean uses [BSD-3-Clause](LICENSE). See [NOTICE](NOTICE) for attribution
and [Lean’s Apache 2.0 license](LICENSES/Lean.txt) for the translated header code.
