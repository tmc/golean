# Maintaining the bindings

Use a trusted libgen checkout with profile support. The generator used here
is `github.com/tmc/libgen` at `bc564686c447788c95d8daf651846f7b91ffb712`
on `golean/versions`. Set LIBGEN to that checkout. A generator that rejects
`-profile` predates this workflow. Use host Clang during generation.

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
with the built-in profile.

```sh
go run ./cmd/golean test v4.37.1 "$LIBGEN"
```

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

The initial native code came from `tmc/libexp` at `a548589a`. The Lean
driver came from `tmc/provably-correct-go` at `910d59c4`.
