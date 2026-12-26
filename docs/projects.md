# Checking project compatibility

Run these optional checks with trusted source trees. Each path must be
an absolute Lake project root with its original `lean-toolchain` and the
listed module already built. The test skips unset paths. No change to
a project's Lake file or Go module is needed.

| Source snapshot | Lake root | Lean | Build target |
| --- | --- | --- | --- |
| tmc/sc at `fde6df3` | repository root | 4.34.0 | SC.Hierarchy |
| tmc/vrf at `7f22ffa` | lean | 4.29.1 | Proofs.RFC9381 |
| tmc/mls at `d7682ef` | proof | 4.29.1 | MLSProof.SecretTree |

```sh
export GOLEAN_TEST_SC=/path/to/sc
export GOLEAN_TEST_VRF=/path/to/vrf/lean
export GOLEAN_TEST_MLS=/path/to/mls/proof
(cd "$GOLEAN_TEST_SC" && lake build SC.Hierarchy)
(cd "$GOLEAN_TEST_VRF" && lake build Proofs.RFC9381)
(cd "$GOLEAN_TEST_MLS" && lake build MLSProof.SecretTree)
go test -count=1 -v ./environment -run '^TestProjects$'
```

Each case checks the defining module, kind, order and exact axiom names
for two theorems. Compare changes with the project sources, including
VRF's `Proofs/Axioms.lean` and MLS's `AxiomPins.lean`. These checks
exercise inspection only. They do not establish source freshness,
statement equivalence, proof replay or native compatibility.

For a release without a native profile, record its exact `release` and
reviewed Lean `revision` in `toolchain/releases/<release>-subprocess.json`.
Check the revision against `lean --githash` and run the relevant project
tests. A full `<release>.json` already supplies the revision for subprocesses.
See [native release maintenance](releases.md) for additional checks.
