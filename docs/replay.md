# Replay a built Lean project

Use [replay](../replay) to recheck a trusted Lake project. Use
[environment](../environment) to inspect the theorem's type, defining
module, dependencies and transitive axioms. Use
[synthesis](synthesis.md) to try candidate terms.

Build the modules first in a clean copy. For the Hello example, run
`(cd examples/hello && lake build Hello)` from the repository root.
The example assumes the pinned Lean 4.37.1 installation with both checkers.

```go
func check(ctx context.Context) error {
    p := replay.Project{
        Dir: "examples/hello",
        Revision: "6be762c4573d467cf3159beda61a8e74cc269a36",
    }
    if _, err := p.Leanchecker(ctx, p.Dir, "Hello"); err != nil {
        return err
    }
    _, err := p.Nanoda(ctx, "Hello", []string{"Hello.add_zero"}, []string{"propext"})
    return err
}
```

Pass a context with a deadline. Lake runs project code. A caller that
requires confinement must install its command constructor in Project.Command.
The default runs ordinary processes. Nanoda needs a writable project
directory for temporary files. Older toolchains may require a matching
lean4export and nanoda_bin on PATH.

## Interpret a result

Leanchecker rechecks the built module names found in the workspace using
Lean's own kernel. Supply the workspace containing the dependencies you
intend to cover. A module count cannot establish which sources produced
those objects.

Nanoda checks an export with a second kernel. An exporter can exit zero
after omitting a requested theorem. CheckExport requires an actual theorem
record with each requested name, including the exact boundaries of quoted
components. Nanoda flattens quoted axiom names. Compare exact axiom names
separately before relying on an allowlist.

Every unsuccessful result includes an error. Missing tools, unusable
executables and failed checks have distinct statuses. A failed check may
indicate a tool error. It does not establish that the proposition is false.
SourceHash covers this package's own non-test Go sources. It excludes
dependencies such as the shared build digest implementation.

## Record the inputs

Require a nil error and a Passed status. Only then is Result.Inputs
available. Save the result alongside the caller's independent expectations.

- Set Project.Revision to a reviewed Lean Git revision to require a match.
  Leaving it empty records the revision selected by Lake without enforcing
  a particular pin. The revision is checked before and after replay.
- Inputs.Root identifies the requested module. Inputs.Modules is the
  sorted inventory of local built modules. Leanchecker checks this list.
  Nanoda checks the requested theorems, not every module listed.
  Missing roots and ambiguous module names fail replay.
- BuildSHA256 covers the workspace passed to Leanchecker or the project
  directory for Nanoda. ProjectSHA256 always covers Project.Dir. Compare
  it with the BuildSHA256 from an environment query on that same directory.
  Both use [the same file selection and hashing](../internal/buildinput/snapshot.go).
- Nanoda records the requested names, the flattened axiom allowlist and
  the SHA-256 of the actual export. It rechecks both the export and its
  configuration after the kernel runs. Both workflows recheck the tool
  executables and build digests before reporting success.

These checks assume a stable, trusted workspace. They cannot detect
changes reverted during replay. They do not prove which external imports
Lake resolved, validate linked libraries or plugins, or establish that the
built modules correspond to current source files. Keep external packages
and the toolchain pinned separately. Avoid concurrent builds.

The caller owns the statement, admissible assumptions and acceptance
decision. For a claim about Go, provably-correct-go additionally tracks
Go source, translation, correspondence tests, mutations, reviews and
receipt dependencies. A Lean-only project can call replay directly.
Neither command establishes that the theorem still says what its author
intended.

## Test the boundary

```sh
GOWORK=off go test -short ./replay
GOLEAN_REPLAY_RELEASE=v4.37.1 GOWORK=off go test -count=1 -v ./replay
```

The live test requires a complete export, rejects a mixed present and
missing request, and checks the same proof with its axiom withheld and
permitted. Require TestReplayLive to run when qualifying a toolchain.
