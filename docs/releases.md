# Maintaining the bindings

Use a trusted libgen checkout with profile support. The generator used here
is `github.com/tmc/libgen` at `bc564686c447788c95d8daf651846f7b91ffb712`
on `golean/versions`. The sibling libgen main at
`75ba014728682ec18bad1464215dfbc2d9a4ceff` reproduces the same 4.37.1
bindings on macOS arm64. Set `LIBGEN=../libgen` for that layout. A generator that rejects
`-profile` predates this workflow. Use host Clang during generation.

## Checking subprocess compatibility

Try an installed release without adding a profile or changing any project pin.

```sh
GOLEAN_TEST_UNPROFILED=v4.34.1 GOWORK=off go test -count=1 -v -run '^TestCompatibilityUnprofiledToolchain$' .
```

The test builds a temporary project, checks transitive `sorryAx` reporting,
replays a proof in a fresh process, inspects an export and requires native
selection to fail. It skips by default. A missing installation fails
the explicit run. Keep the fixture on a release without an embedded revision.

## Trying a new release

Install the exact release with elan. From GoLean's root, put the proposed
profile outside the checkout. Change the release label for the next trial.

```sh
release=v4.37.1
dir=$(mktemp -d)
go run ./cmd/golean add "$release" > "$dir/candidate.json"
```

Review the profile and the exclusions below. For 4.37.1 the reviewed
profile includes `"retire": ["lean_string_data"]`. Do not copy exclusions
forward without checking the new headers. Run the preview with the
reviewed file and a trusted local installation.

```sh
go run ./cmd/golean preview "$dir/candidate.json" "$LIBGEN"
```

Preview validates the candidate against the installation, runs the
generator and its check in scratch, compares the surface with the checkout
and runs native tests against the candidate. It executes native code.
It does not embed a profile, approve a runtime, or change the checkout.
For the checked-in profile, regeneration must reproduce the generated
files exactly. For a different release, review all changes, including
lost C comparisons. Every listed inline comparison must actually pass.

For a release already in GoLean's embedded inventory, run the same checks
with the built-in profile, or run `golean qualify` across installed toolchains:

```sh
go run ./cmd/golean test v4.37.1 "$LIBGEN"
go run ./cmd/golean qualify -releases v4.29.1,v4.34.0,v4.36.0,v4.37.1 -native -json
```

`golean qualify` builds a temporary Lean project for each listed release,
runs `toolchain.Subprocess`, `lake.Check`, and differential oracle checks
(`environment_oracle`, `compiler_oracle`, `bind_codegen`,
`replay_leanchecker`, `lean_eval_oracle`), and runs native `liblean`/root
tests only when `-native` is passed and the release matches the current
host platform and `liblean.HeaderRelease`. Its JSON report records
`native_executed: false` whenever native execution did not run on that
platform/release. See [stability and compatibility](stability.md) for the
package and platform matrix.

## Adding a release

1. Install the exact Lean toolchain. Run `go run ./cmd/golean add v4.37.1`
   with its release label to print a candidate JSON profile. Review the
   output before putting it in `toolchain/releases/<release>.json`.
2. Check the target, counter model, exclusions and header changes. A
   `retire` entry requires a formerly skipped declaration to be gone.
   An `unavailable` entry requires the declaration to exist in the header
   and be absent from the shared library. Never waive a missing symbol
   required by the Go object layer.
3. Run `go run ./cmd/golean test <release> $LIBGEN` and repeat for the
   existing profiles. Compare the actual C operation with Go at the counter
   boundary. A new counter model needs a separate implementation and tests.
4. For a persistent binding set, in a fresh checkout run the commands below.
   Review API changes before replacing an existing binding set.

```sh
release=v4.37.1
root="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---$release"
go run -C "$LIBGEN" ./cmd/gen-lean -include "$root/include" \
  -profile "$PWD/toolchain/releases/$release.json" -output "$PWD/candidate"
go run ./cmd/golean diff liblean/surface.json candidate/surface.json
```

The diff reports declarations, parameter and return types, and binding or
inline status. It does not compare inline bodies or establish ABI equivalence.
The candidate directory contains generated files only. Keep the handwritten
tests in `liblean` when actually updating the package. Run the default suite
on the selected release after regeneration. Release approval also needs
target-specific testing and review of the generated exclusions.

## Checking the native runtime

Compare the installed runtime with the library extracted from a verified
upstream release archive before adding a platform digest. For the macOS
arm64 migration, the [4.37.1 release](https://github.com/leanprover/lean4/releases/tag/v4.37.1)
archive `lean-4.37.1-darwin_aarch64.tar.zst` had SHA-256
`0df6123af7fc756bd9f5688afebf700f1bf6412d997e581b27e341afb45c8a75`.
The extracted `lib/lean/libleanshared.dylib` matched the installed bytes.
The library digest lives in `toolchain/runtime-v4.37.1-darwin-arm64.sha256`.

The Linux arm64 archive `lean-4.37.1-linux_aarch64.tar.zst` had SHA-256
`58a922df91f3ffb084639f0cacc2cf370716c520a41d26c2a4da7e22fc31078f`.
Its extracted `lib/lean/libleanshared.so` matched the VM installation and
`toolchain/runtime-v4.37.1-linux-arm64.sha256`. This digest covers only
the main library.

The Linux amd64 archive `lean-4.37.1-linux.tar.zst` had verified GitHub
release SHA-256
`dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1`.
Its extracted `include/lean/{config.h,lean.h,mimalloc.h}` are byte-identical
to `darwin-arm64` and `linux-arm64`; `include/lean/version.h` differs only in
`LEAN_PLATFORM_TARGET` (`"x86_64-unknown-linux-gnu"`), matching
`liblean/target_linux_amd64.go`. Static ELF dynamic-symbol inspection of its
extracted `lib/lean/libleanshared.so` (SHA-256
`56ded81cf7e8314eaa45126b793749b574a7dfe82f780b5412704a53faebce5e`, stored in
`toolchain/runtime-v4.37.1-linux-amd64.sha256`) confirmed all 213 symbols in
`liblean/surface.json` and `lean_initialize_runtime_module` are exported and
retired `lean_string_data` is absent. Profile metadata lives in
`toolchain/releases/v4.37.1-linux-amd64.json`. Native execution on a real
`x86_64` Linux host is gated by `scripts/qualify-linux-amd64.sh` and the
`linux-amd64-native` job in `.github/workflows/axioms.yml`.

For Linux arm64 use the profile ending in `-linux-arm64.json`. Generation
with libgen 75ba0147 differs from macOS in the version header digest,
the platform string and floating-point min/max translations. Keep the
shared macOS output and review `liblean/target_linux_arm64.go` on every
regeneration. The generated variable name can change. Check
`TestPlatformTarget` against each installed header and run the C comparisons
on both the shared and freshly generated bindings.

For v0.3.0, Lean 4.37.1 ran native calls, closures, callbacks and Hello on
macOS arm64 and Ubuntu 24.04 arm64. The Ubuntu VM also passed all 361
inline comparisons against the Lean C headers. Earlier Linux checks
covered compiler inspection and environment queries.
The parity tests enable a private cache even with
the default cache off. `liblean/target_linux_amd64.go` sets the Linux amd64
target triple (`x86_64-unknown-linux-gnu`) and cross-builds (`GOOS=linux
GOARCH=amd64 CGO_ENABLED=0`) pass `go build` and `go vet`; native execution
on `linux/amd64` has not yet been run locally. See
[callbacks](callbacks.md) and [concurrency and lifetimes](concurrency.md) for
runtime and cross-thread details.

Update both lean-toolchain files together. Rebuild the example, regenerate
its wrapper from the selected release, and exercise the actual loader.

```sh
(cd examples/hello && lake build Hello)
go run ./cmd/golean bind examples/hello Hello main > "$dir/hello_gen.go"
cp "$dir/hello_gen.go" examples/hello/hello_gen.go
GOWORK=off CGO_ENABLED=0 GOLEAN_TEST_HELLO=1 GOLEAN_TEST_RICH=1 \
  GOLEAN_TEST_RELEASE=v4.37.1 GOLEAN_REPLAY_RELEASE=v4.37.1 \
  GOLEAN_QUERY_CACHE=off go test -count=1 -timeout 25m ./...
GOWORK=off CGO_ENABLED=0 go run ./examples/hello
GOWORK=off CGO_ENABLED=0 go run ./examples/verify
GOWORK=off CGO_ENABLED=0 go run ./examples/native
GOWORK=off CGO_ENABLED=0 go run ./examples/repair
GOWORK=off CGO_ENABLED=0 go run ./examples/callbacks
```

The initial native code came from `tmc/libexp` at `a548589a`. The Lean
driver came from `tmc/provably-correct-go` at `910d59c4`.

## Preparing a GoLean release

Start from a clean commit. Review the changes since the last tag and record
the Lean and Go versions used. Keep generated binaries and Lake build
products out of the source archive.

Run the [Lean matrix](../.github/workflows/axioms.yml) on each supported
release. Require the named tests to pass, including the selected
`TestCrossVersionMatrix` subtest. The 4.37.1 job also requires external kernel
replay, proof sessions and repair, native bindings, callbacks and both live
checks in the standalone Go consumer. Use the native checks above on each target
platform. Report cross-builds separately from native runs.

Check the source archive from a fresh directory outside the workspace.
The [Fuzztape module](../exp/fuzztape) needs Go 1.26 and has its own tests.

```sh
export GOWORK=off
go mod verify
go vet ./...
go test -short -count=1 ./...
go mod verify -C exp/fuzztape
go vet -C exp/fuzztape ./...
go test -C exp/fuzztape -count=1 ./...
```

Record the commit, archive checksum, platform results and any unrun
checks alongside the release notes. The short run omits live Lean checks.

## Upstream Lean monitoring

`.github/workflows/upstream-lean-check.yml` and `scripts/check-upstream-lean.sh`
test the most recent stable release and release candidate weekly with
read-only repository permissions. An exact manual pin selects one candidate.
The job compares headers and runs `golean qualify` on reviewed revisions.
Other pins run `TestCompatibilityUnprofiledToolchain` with the query cache
disabled. Skipped checks, missing releases or failed probes fail the job.
A dry run without `--inspect` only lists candidates.

## Local test loops

Compare 16 individual proof checks to a batch in the same warm session.
The synthetic 8 MiB artifact makes the cost of checking inputs visible.
Record host load alongside `ms/proof`. This excludes fresh replay.

```sh
GOLEAN_TEST_RELEASE=v4.37.1 GOWORK=off go test -run '^$' -bench '^BenchmarkCheckProof$' ./proof
```

Routine fast loop (skips native probe builds, C comparisons, live LSP, and
installed-toolchain CLI cases):

```sh
GOWORK=off go test -short -count=1 ./...
```

Routine package development loop (includes native probe, inline C comparisons,
callbacks, and batch mutation checks on the pinned release):

```sh
GOWORK=off go test -count=1 . ./liblean ./internal/bind ./replay
```

Heavy live, cross-version, and full qualification loops:

- `GOLEAN_TEST_RELEASE=v4.37.1 GOWORK=off go test ./proof . -run 'TestLiveProof|TestIntegrationConsumerLive'`
  runs live proof sessions and the standalone external Go consumer (which builds
  a temporary Lean project and native library).
- `GOWORK=off go run ./cmd/golean qualify -releases v4.29.1,v4.34.0,v4.36.0,v4.37.1 -native -json`
  runs full four-version subprocess, differential, and native qualification.
- `./scripts/qualify-linux-amd64.sh` runs the strict non-skip native gate on a
  real `linux/amd64` host.
- The CI matrix runs the cross-version replay once per release. The MCP,
  search, proof trace and proof benchmark fixtures use v4.37.1. Run the
  [optional Fuzztape suite](../exp/fuzztape) from its own module.
