# Reviewing built Lean modules

Build the experimental tools from the GoLean checkout.

    GOWORK=off go install ./exp/cmd/leanindex ./exp/cmd/verify

Use a trusted project, dependencies and toolchain. For example, from
examples/hello with the Go bin directory on PATH, run

    lake build Hello
    leanindex build Hello
    leanindex lookup Hello.add
    leanindex refs Hello.add
    leanindex deps Hello.add_zero
    leanindex modules Hello

The last four commands read leanindex.json offline. Use -index before the
operation to choose a file. A build replaces the specified output after
validation. Include multiple module names in one build to see references
between modules. The index covers non-internal declarations defined in
those modules. Edges are direct. A dependency outside this set appears
by name, but its definition and module are outside the index. Source
locations identify files, without line numbers.

## Maintaining a baseline

From the same Lake root, create a baseline and review the entire file
including each exact transitive axiom list.

    verify -update Hello
    git diff --no-index /dev/null golean.json
    verify

Once a reviewed golean.json is in Git, compare a fresh inspection to the
baseline in a chosen revision. This reads the old JSON directly from Git.
It does not check out or build the old source tree.

    verify -diff HEAD
    verify -diff HEAD~1

Use -root for a different Lake root and -manifest for a different local
JSON path. A plain -update reuses the previous module list. Passing modules
to -update replaces the list. Review changes to coverage explicitly.

Verification checks the exact declaration set, kinds, canonical statement
hashes, available body hashes, direct dependencies, implementation flags,
printed types, axioms and input digests. A changed definition can cause a
failure while a theorem's statement stays identical. Definition bodies
must be present. Missing local sources, empty modules and sorryAx also
fail, including during updates. A new baseline may still contain arbitrary
other axioms. The project owner decides which to approve. Keep the baseline
under review separately from changes it checks.

## Scope and trust

These are strict snapshots. A different build, a presentation change or a
source edit outside the selected modules can cause a mismatch. The report
distinguishes each from a statement change. The tool records the Go build
version when available, otherwise (devel). The Lean toolchain identity
and embedded query digest are enforced. A producer version label alone
does not determine acceptance.

Build in a clean checkout before checking. The tool compares source and
artifact digests at both ends of an immutable batch and checks timestamps.
It cannot prove an artifact came from a given source, detect changes undone
during inspection, or hash arbitrary files read by build scripts outside
the Lake root. Keep builds serialized with inspection. Lake and trusted
dependencies run with your permissions. This is neither a sandbox nor an
independent kernel replay.
