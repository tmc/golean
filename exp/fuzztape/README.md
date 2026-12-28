# exp/fuzztape

Optional stateful property-testing, counterexample refutation, shrinking, and
paired-control harness for GoLean built on `github.com/tmc/fuzztape`.

Because `exp/fuzztape` is an isolated nested Go module (`go 1.26`) with its own
`go.mod`, root `GOWORK=off go test ./...` ignores it and keeps GoLean's root
`go.mod` free of external fuzzing dependencies.

Use Go 1.26 or later with a sibling checkout of `github.com/tmc/fuzztape`
at `../fuzztape` relative to the GoLean root (tested with v0.6.0).
The module resolves both dependencies from local source.

## Commands

The default runs the model, shrinking and refutation tests. Select Lean 4.37.1 to add live workers and proof controls.

```sh
GOWORK=off go vet -C exp/fuzztape ./...
GOWORK=off go test -C exp/fuzztape ./...
GOLEAN_TEST_RELEASE=v4.37.1 GOWORK=off go test -C exp/fuzztape -v -count=1 ./...
```

Run individual suites:

```sh
# Stateful worker lifecycle machine, 4 invariants, and seeded-fault shrinking
GOWORK=off go test -C exp/fuzztape -v -count=1 -run TestWorker ./...

# Typed counterexample refutation, failure-preserving shrinking, and replay
GOWORK=off go test -C exp/fuzztape -v -count=1 -run TestRefute ./...

# Paired clean-vs-mutation controls and trace-link artifacts
GOWORK=off go test -C exp/fuzztape -v -count=1 -run TestPairedControls ./...
```

Replay a `fuzztape` replay token printed by any failing run:

```sh
GOWORK=off go test -C exp/fuzztape -v -count=1 -fuzztape.replay=ft1_...
```
