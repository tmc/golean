# Maintaining the bindings

From the golean module root, with the local elan installations and a sibling libgen
checkout, run the following commands.

```sh
go run ./cmd/golean test v4.37.1 ../libgen
```

The command generates twice in scratch, verifies the output and
executes the focused native tests. Use host Clang for generation. Keep
Lean's bundled compiler off the front of PATH during that step.

## Adding a release

1. Install the exact Lean toolchain. Run `go run ./cmd/golean add v4.37.1`
   with its release label to print a candidate JSON profile. Review the
   output before putting it in `toolchain/releases/<release>.json`.
2. Check the target, counter model, exclusions and header changes. A
   `retire` entry requires a formerly skipped declaration to be gone.
   An `unavailable` entry requires the declaration to exist in the header
   and be absent from the shared library. Never waive a missing symbol
   required by the Go object layer.
3. Run `go run ./cmd/golean test <release> ../libgen` and repeat for the
   existing profiles. Compare the actual C operation with Go at the counter
   boundary. A new counter model needs a separate implementation and tests.
4. For a persistent binding set, in a fresh checkout run the commands below.
   Review API changes before replacing an existing binding set.

```sh
release=v4.37.1
root="${ELAN_HOME:-$HOME/.elan}/toolchains/leanprover--lean4---$release"
go run -C ../libgen ./cmd/gen-lean -include "$root/include" \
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
