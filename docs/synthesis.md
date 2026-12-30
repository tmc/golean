# Extracting terms and checking conjectures

Use a trusted Lake project, packages and toolchain. Build the modules first.
The experimental checker consumes kernel expressions. To iterate on Lean
source, tactics or notation, use [editor.Session](../editor) for unsaved
edits and diagnostics.

## Export a corpus

From the GoLean checkout, run

    GOWORK=off go install ./exp/cmd/leancorpus
    cd examples/hello
    lake build Hello
    leancorpus -out hello.jsonl Hello

Omit the module list to discover locally built modules. This covers the
local build tree, including old artifacts if present. Use a clean build
when coverage matters. Pass -internal to include internal names or
-types-only to omit proof and definition bodies. All flags precede modules.
The tool imports the selected modules together, without loading project
extensions, then walks each module's own constants. It does not search
the entire environment for each declaration. A private temporary file
holds one JSON record per line until Lean finishes and the inputs pass
validation. Use -out for atomic replacement. Discard stdout on error.

Each golean.synthesis/v1 record carries a declaration id derived from its
structured Lean name and kind, a statementID, and a bodyID when available.
Join snapshots by id and compare the other two separately. A module move
does not change the id. Renames do. A statement match is structural and
does not establish equivalence of definitions behind the statement.
bodyStatus distinguishes present, omitted and unavailable. An unavailable
proof cannot be replayed.

## Generate terms

The statement and body arrays are separate postorder DAGs. Child indices
refer to earlier rows in the same array. The final row is the root.
A missing index means zero. The supported shapes are

| kind | fields |
| --- | --- |
| bvar | index, counting outward from the nearest binder |
| forall, lambda | args [domain, body], binder, optional hint |
| let | args [type, value, body], nonDep, optional hint |
| const | name components and universe levels |
| sort | one universe in levels |
| app | args [function, argument] |
| proj | structure name, field index and args [object] |
| nat, string | literal as text |

Binder styles are default, implicit, strictImplicit and instImplicit.
Only the final child of a binder enters its scope. A shared node can
appear in several scopes. Resolve each bvar in its occurrence's context.
A name component has text and an optional numeric flag. Universe levels
are zero, param with a positional index, succ with one child, and max
or imax with two children. Universe children are nested in args.
The expression identity includes the universe arity and binder style.
It ignores binder hints, universe spelling, metadata and DAG sharing.
These hashes are separate from the environment package's v1 hashes.

## Check generated statements and proofs

Replay a theorem from the exported corpus with jq.

    jq -sc '[.[] | select(.name == "Hello.add_zero") |
      {parameters: (.universes | length), statement, proof: .body}]' hello.jsonl |
      leancorpus -check Hello

For iterative search, run one process per project and module set.

    leancorpus -serve Hello

Send successive JSON arrays to stdin. Each response is one JSON line
with provenance and results in request order. For example, send

    [{"statement":[{"kind":"const","name":[{"text":"False"}]}]}]
    [{"statement":[{"kind":"const","name":[{"text":"True"}]}],"proof":[{"kind":"const","name":[{"text":"True"},{"text":"intro"}]}]}]

The first result is proposition. Even False is a well-formed proposition.
The second result is proved. The checker tests each supplied proof as a
fresh kernel theorem and discards that temporary environment. Inspect the
reported transitive axioms before accepting any proof. A dependency on
sorryAx produces sorry. Other negative statuses are ill_typed,
not_proposition and invalid_proof. The latter includes kernel rejection
for resource limits. Use a proof field for every candidate when seeking
proofs. A missing or null proof requests only proposition checking.

-check exits unsuccessfully on any negative result. -serve keeps running
after negative results. Malformed graphs, changed build inputs and worker
failures end the request stream. In Go, use synthesis.Open once, call
Checker.Check repeatedly, then Close. The checker hashes local sources
and build artifacts around each batch. Batch multiple candidates to
amortize that cost. Reopen on external dependency changes. Serialize
rebuilds and inspection. Digest comparisons cannot detect edits reverted
before the closing check or establish that a build came from its sources.

The stdio protocol is an agent integration point. It accepts structured
terms only, with no source evaluation or network listener. Lake can run
code with your permissions. This is not a sandbox.

On macOS and Linux, corpus export, checking and theorem comparison reuse
compiled Lean workers across runs. Only the executable is cached. Each
request still checks its project inputs. Set `GOLEAN_QUERY_CACHE=off` to
run the scripts directly. See [inspection](inspection.md) for cache trust
and permissions.

## Compare a theorem with an independent proposition

Use `MatchProposition` on a freshly built, trusted Lake project when the
caller knows what a monomorphic theorem should say. Supply the expected
Lean term independently of the theorem under review.

```go
m, err := synthesis.MatchProposition(ctx, dir, synthesis.Proposition{
    Module:   "Demo",
    Theorem:  "Demo.addZero",
    Imports:  []string{"Init"},
    Expected: "∀ n : Nat, n + 0 = n",
})
if err != nil {
    return err
}
if !m.DefEq {
    return errors.New("unexpected theorem statement")
}
```

For several comparisons, call `synthesis.MatchPropositions(ctx, dir, queries)`
with a nonempty slice of `synthesis.Proposition`. Use the same module and
ordered imports throughout. Lean elaborates all expectations before
loading the candidate module as data. Results follow input order. A type
mismatch sets `DefEq` to false for that entry. An error, such as a missing
theorem, discards the entire batch.

The expected term is elaborated with the specified imports (default
`Init`). They must be dependencies of the theorem module. An import that
brings the candidate module into scope, even indirectly, is rejected.
The kernel compares the two types by definitional equality. A transparent
definition can make them equal even if their structural IDs differ.

The expected term must type-check in the original import environment.
For example, elaborating this inline expression can generate a new Lean
helper declaration that is absent from those imports.

```lean
match (some true : Option Bool) with | some b => b = true | none => False
```

In that case `MatchProposition` returns an error and a zero `Match`. Treat
the comparison as unavailable. A genuine type mismatch returns
`DefEq == false` with a nil error and both statement IDs.

To compare this predicate, define it in a trusted module such as `Base`
that the theorem module imports.

```lean
def ViaMatch (x : Option Bool) : Prop :=
  match x with
  | some b => b = true
  | none => False
```

Rebuild both modules, include `Base` in `Imports`, and set `Expected` to
`ViaMatch (some true)`. Keep the predicate independent of the candidate.

The comparison does not replay the proof. A theorem proved with `sorry`
can match. Check `m.Axioms` against your policy, including rejection of
`sorryAx`, and compare `m.Modules` and `m.Provenance` against independent
pins. The project snapshot excludes external sibling dependencies.
Keep builds separate from checks. Lake, trusted imports and the expected
term can run code with your permissions.
