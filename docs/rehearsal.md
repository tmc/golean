# Lean Upgrade Rehearsal

`exp/cmd/rehearse` dry-runs a Lean 4 toolchain upgrade (`-from` → `-to`)
across GoLean's five verification layers in isolated temporary directories and
reports a deterministic `golean.rehearse/v1` summary.

## Safety Guarantees

- **No toolchain fetches**: never invokes `elan toolchain install`. Missing
  local toolchains are reported as `missing_prerequisite`.
- **No pin mutations**: never edits `lean-toolchain`, `toolchain/releases/`, or
  `liblean/`.
- **Read-only on consumer trees**: copies the sample project (excluding `.lake`
  and `.git`) into temporary directories under `$TMPDIR` and cleans up on exit.
- **No untrusted builds**: only `examples/hello` inside `-repo` runs by
  default. External `-sample` paths are refused with `skipped` unless
  `-trust-sample` is explicitly passed.
- **Explicit generator**: `-libgen` is never auto-guessed. Omit it to inspect
  profiles and sample checks without binding regeneration (Phases 2–3 report
  `missing_prerequisite`).

## Rehearsing `v4.36.0` → `v4.37.1`

From the GoLean repository root with `v4.36.0`, `v4.37.1`, host `clang`, and a
trusted `libgen` checkout (supporting `cmd/gen-lean -profile`):

```sh
GOWORK=off go run ./exp/cmd/rehearse \
  -from v4.36.0 \
  -to v4.37.1 \
  -libgen /path/to/libgen
```

Emit machine-readable JSON for automation or archiving:

```sh
GOWORK=off go run ./exp/cmd/rehearse \
  -from v4.36.0 \
  -to v4.37.1 \
  -libgen /path/to/libgen \
  -json
```

Skip native C comparison tests (`-skip-native`) or sample checks (`-skip-sample`)
when iterating on one layer:

```sh
GOWORK=off go run ./exp/cmd/rehearse -from v4.36.0 -to v4.37.1 -libgen /path/to/libgen -skip-native
```

## Rehearsing an Unembedded Local Candidate

If a newer release is already installed locally via `elan` but not yet added to
`toolchain/releases/`, pass it as `-to` directly (or supply a candidate JSON
profile generated via `golean add` with `-to-profile`):

```sh
GOWORK=off go run ./exp/cmd/rehearse \
  -from v4.37.1 \
  -to v4.34.1 \
  -skip-native \
  -include-candidate
```

Unembedded candidates are marked `candidate-unembedded`, their unpinned runtime
digest is reported as `expected_change`, and Phases 4–5 (`leanvet` and
`leandiff`) inspect them cleanly via the explicit toolchain override without
mutating `toolchain/`.

To rehearse an external consumer project (read-only copy into `$TMPDIR`):

```sh
GOWORK=off go run ./exp/cmd/rehearse \
  -from v4.36.0 \
  -to v4.37.1 \
  -libgen /path/to/libgen \
  -sample /path/to/project \
  -mod MyModule \
  -trust-sample
```

## Rehearsing several Lake projects

Use `-projects` to check each project's current pin against one target.
Each `path` names the root to copy, relative to the JSON file unless
absolute. By default that root is a Lake project. For a nested project,
set `lakeDir` to its slash-separated subdirectory inside the copied root.
This lets a project such as `proof` read `../testdata/tree-math.json`
from its own copy. Absolute paths, `..`, and symlinks inside the snapshot
are rejected for `lakeDir`. Name every module required by the full
leanvet audit. The optional `from` field asserts the current release.

```json
{
  "projects": [
    {"name": "demo", "path": "examples/hello", "modules": ["Hello"]},
    {"name": "client", "path": "../client", "lakeDir": "lean", "from": "v4.36.0",
     "modules": ["Client.Core", "Client"]}
  ]
}
```

Review all paths, Lake files, and dependencies before passing
`-trust-sample`. The flag authorizes builds of **every** listed project.
Builds can execute code and fetch dependencies with your permissions.
The runner takes a fresh copy of regular project files for each project,
excluding `.git` and `.lake`, then builds two independent copies. Use
self-contained snapshot roots without symlinks or dependencies outside
the copied tree.

```sh
GOWORK=off go run ./exp/cmd/rehearse -projects projects.json \
  -trust-sample -to v4.37.1 -libgen /path/to/libgen -json > report.json
```

The `golean.rehearse.projects/v1` report preserves configuration order.
`affected` lists the names of projects with failures or missing evidence.
Each entry in `projects` includes its configured modules, verdict, and
either a setup diagnostic or the full single-project report. Inspect
`report.declDiff.regressions` and `report.declDiff.incompleteCoverage` for
declaration and module names. A failed build can leave the entire project's
module set unverified. The runner continues to the next project. A failure
takes precedence over incomplete coverage for the aggregate exit code.

A successful project with a changed release, verified target native tests,
and declaration evidence for every module can include `pinPatch`. This
unified diff changes only the one-line, newline-terminated
`leanprover/lean4:v4.x.y` pin. The runner never applies patches. Review
each proposal in its snapshot root. The patch path includes `lakeDir`. For example, to check applicability
without changing any files, run from the directory containing `report.json`:

```sh
jq -er '.projects[] | select(.project.name == "client") | .pinPatch // empty' report.json |
  git -C ../client apply --check -
```

`-skip-native` allows a partial rehearsal and suppresses all patches.
`-from`, `-from-profile`, `-sample`, `-mod`, and `-skip-sample` apply only
to single-project runs.

## Reading the Report

Each check is classified into one of six statuses:

| Status | Meaning |
| --- | --- |
| `passed` | Invariant held with no drift (reproducible bindings, passing native/inline tests, identical exports/declarations). |
| `expected_change` | Expected cross-release delta: revision/lake/header hash changes, reviewed ABI additions/retirements, unpinned candidate runtime digest, `buildSHA256` change, or stdlib-only (`Init`/`Std`/`Lean`) transitive `externDeps` churn and deliberately excluded external stdlib dependencies backed by verified toolchain `.olean` origin evidence and disclosed in the report. |
| `failed` | Real regression or broken check: `gen-lean`/`-check` failure, byte-for-byte mismatch against checked-in `liblean/`, unretired lost inline C comparison, native or `TestInline/*` failure or silent skip, `lake build` failure, export/layout drift, new `leanvet` error/critical findings, or user-declaration semantic/type/body/axiom/direct-trust regression. |
| `incomplete` | Incomplete verification coverage: missing required declaration evidence (`axioms`, `body`, `dependencies`, `kind`, `type_hashes`, `trust_flags`) or unresolved local/unclassified dependencies without verified standard-library origin proof. |
| `skipped` | Explicitly disabled (`-skip-native`, `-skip-sample`), untrusted external sample without `-trust-sample`, subprocess-only native phase, or `bind.Generate` on the release not matching checked-in `liblean.HeaderRelease`. |
| `missing_prerequisite` | Missing local `elan` toolchain, missing/invalid `-libgen`, missing `clang`, or missing sample path. |

## Exit Codes

- `0`: verdict is `passed` or `passed_with_expected_changes` (no `failed`, `incomplete`, or `missing_prerequisite` checks).
- `1`: one or more `failed` checks (or any `incomplete` or `missing_prerequisite` check when `-strict` is set).
- `2`: usage, flag, or setup error, or `incomplete` / `missing_prerequisite` when `-strict` is not set (so CI and callers distinguish incomplete coverage or absent prerequisites from real regressions).

## Run the integration tests

Install the releases used by the tests locally and select a trusted libgen
checkout. Run from the GoLean checkout.

    GOLEAN_TEST_REHEARSE=1 GOLEAN_TEST_LIBGEN=/path/to/libgen GOWORK=off \
      go test -timeout 20m -count=1 ./exp/internal/rehearse ./exp/cmd/rehearse
