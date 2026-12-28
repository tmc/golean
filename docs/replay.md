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
    p := replay.Project{Dir: "examples/hello"}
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
Paths and digests identify the observed binaries. SourceHash covers this
package's Go sources apart from test files. Record the selected Lean
revision, project inputs and policy separately.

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
