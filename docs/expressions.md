# Expressions, proofs, and trust boundaries

This guide covers the pure-Go expression AST (`expr`), declaration bridges in
`environment`, and Lean-backed evaluation, isolated environment branching,
theorem verification, and proof repair in `proof`.

## Pure-Go AST (`expr`)

`github.com/tmc/golean/expr` models Lean 4 kernel expressions, universe levels,
hierarchical names, and declarations in `go/ast` style using only the Go
standard library.

### Names, levels, and expressions

- **`expr.Name` and `expr.Component`**: Hierarchical Lean identifiers with string
  or numeric components (`StrName`, `ParseName`, `Append`, `Num`, `Equal`,
  `String`). Guillemeted segments (`«...»`) round-trip through `ParseName` and
  `String`.
- **`expr.Level`**: Universe levels (`Zero`, `Succ`, `Max`, `IMax`, `Param`,
  `MVarLevel`) with `Equal`, `Subst`, `CollectParams`, and `Normalize`
  (applying `imax(a, 0) = 0`, `imax(a, b+1) = max(a, b+1)`, subsumption, and
  canonical sorting).
- **`expr.Expr` nodes**: `*BVar`, `*FVar`, `*MVar`, `*Sort`, `*Const`, `*App`,
  `*Lam`, `*Forall`, `*Let`, `*Lit` (`LitNat`, `LitString`), `*Proj`, and
  `*MData`, constructed with `NewBVar`, `NewFVar`, `NewMVar`, `NewSort`,
  `NewConst`, `NewApp`, `Apps`, `NewLam`, `NewForall`, `Arrow`, `NewLet`,
  `NatLit`, `StrLit`, `NewProj`, and `NewMData`.
- **`expr.Decl`**: Kernel declarations (`*AxiomDecl`, `*DefDecl`,
  `*TheoremDecl`, `*OpaqueDecl`) with `Validate()` checking closedness,
  absence of `FVar`/`MVar`/`LevelMVar`, valid names, and declared universe
  parameters.

### DAG memoization, substitution, and hashing

Shared Lean terms form directed acyclic graphs (DAGs). All AST operations
memoize visited pointers and guard against cycles and excessive depth
(`maxExprDepth = 65536`), keeping shared-DAG complexity `O(V + E)`:

- **Traversal**: `Walk`, `Inspect`, `InspectDepth` (memoized on `(node, depth)`),
  and `Transform`.
- **Substitution**:
  - `Instantiate(body, arg)` and `InstantiateRev(body, args...)` replace loose
    de Bruijn variables `BVar(0..n-1)` with `args[n-1..0]` (matching Lean's
    `Expr.instantiateRev`) while shifting remaining loose variables and lifting
    loose variables inside replacements.
  - `Abstract(body, fvars...)` binds `FVar`s back to de Bruijn indices so
    `InstantiateRev(Abstract(body, xs...), fvars...)` round-trips.
  - `ReplaceFVar`, `InstantiateLevelParams`, and `StripMData`.
- **Predicates and identity**:
  - `HasLooseBVars`, `LooseBVarRange`, `HasFVars`, `HasMVars`, `HasSorry`,
    `UsedConstants`.
  - `Equal(a, b, stripMetadata)` performs alpha-equivalence (ignoring binder
    display names while comparing `BinderInfo` and `Let.NonDep`).
  - `CanonicalHash(e, params)` computes a SHA-256 hex digest invariant to Go
    pointer sharing, stripping `MData`, dropping binder display names, and
    renaming declared universe parameters positionally.
  - `ExactHash(e, params)` preserves `MData`, binder display names, and exact
    universe parameter names.

## Bridges from `environment` and `exp/synthesis`

GoLean provides lossless bridges into `expr.Expr` without duplicating wire
schemas:

- **`environment`**: `DecodeExpr(nodes []Node) (expr.Expr, error)`,
  `(*Declaration).TypeAST()`, and `(*Declaration).BodyAST()` convert the
  postorder `Node` DAGs emitted by `internal/leanquery/query.lean` into shared
  `expr.Expr` DAGs, parsing Lean's printed level syntax and normalizing binder
  hints.
- **`exp/synthesis`**: `(Expr).ToAST(params []string)` and
  `FromAST(e expr.Expr, params []expr.Name)` bridge experimental synthesis
  terms. `FromAST` preserves DAG sharing via pointer memoization and explicitly
  rejects `FVar`, `MVar`, and universe metavariables.

## Interactive evaluation and `proof`

Package `proof` provides a consolidated, non-`exp` interface over a persistent
Lean worker (`internal/proofworker`). It does not import any `exp/` package.

### Kernel vs Meta evaluation (`ModeKernel` vs `ModeMeta`)

`(*Env).InferType`, `(*Env).WHNF`, and `(*Env).IsDefEq` accept closed
`expr.Expr` inputs (`FVar`, `MVar`, and loose `BVar`s are rejected client-side
with `ErrRejected`) and take `EvalOptions`:

- **`ModeKernel`**: Runs Lean's kernel checker, reducer, and definitional
  equality (`Lean.Kernel.check` / `whnf` / `isDefEq`). Kernel mode uses strict
  kernel transparency and ignores `@[reducible]` / `@[irreducible]` Meta
  attributes.
- **`ModeMeta`**: Runs `MetaM` type inference, reduction, and `isDefEq` under
  `EvalOptions.Reducibility`:
  - `ReducibleDefault`: standard Meta reducibility (`reducible` + semireducible).
  - `ReducibleOnly`: unfolds `@[reducible]` definitions only.
  - `ReducibleAll`: unfolds all non-opaque definitions (including `@[irreducible]`).
  - `ReducibleOpaque`: does not unfold definitions.

### Isolated environment branches (`*Env`)

`Session.Root()` returns the base imported environment. Mutations never happen
in place:

- `(*Env).Fork(ctx)` creates a copy-on-write sibling branch.
- `(*Env).AddDecl(ctx, decl, policy)` and `(*Env).DefineTheorem(ctx, name, propSrc, proofSrc, policy)`
  return a **new** child `*Env` containing the added declaration. The receiver
  `*Env` and all sibling branches remain untouched.
- If checking fails (type mismatch, `sorry`, open goals, or policy violation),
  no child `*Env` is returned and no declaration leaks into the parent, siblings,
  or root.
- `(*Env).Release(ctx)` retires a non-root branch; subsequent operations on that
  `*Env` (or on any `*ElaboratedProp` elaborated against it) return
  `ErrStaleHandle`.

### Trusted elaboration vs independent verification

Package `proof` separates trusted elaboration from independent verification:

1. **Trusted elaboration** (`Elaborate`, `CheckProof`, `DefineTheorem`,
   `StartGoal`, `Try`, `TryMany`, `ModeMeta`): runs inside the imported project
   environment (`loadExts := true`) where project macros, tactics, and
   initializers execute with caller permissions.
2. **Independent verification** (`VerifyReplay`, `ReplayScript`, `CheckDecl`,
   `AddDecl`):
   - `CheckDecl` and `AddDecl` check closed `expr.Decl` kernel terms.
   - `VerifyReplay` and `ReplayScript` perform two independent checks: (a)
     compile a standalone Lean replay script in a fresh Lean process
     (`FreshProcessOK`), and (b) extract the closed `*expr.TheoremDecl` and
     check it in a separate `loadExts := false` kernel worker (`KernelChecked`),
     matching `StatementID` (`CanonicalHash`) against the original goal.
3. **`AxiomPolicy`**: Classifies axioms into `AxiomCore` (`propext`,
   `Classical.choice`, `Quot.sound`), `AxiomCompiler` (`Lean.ofReduceBool`,
   `Lean.trustCompiler`, `*._native.*`), `AxiomSorry` (`sorryAx`), and
   `AxiomCustom`. `sorryAx` is **unconditionally rejected**, even if listed in
   `AxiomPolicy.AllowCustom`. `CoreAxiomPolicy()` permits core axioms only.

### End-to-end examples

- **`examples/verify`** (`v0.3` client): elaborates `∀ n : Nat, n + 0 = n`,
  verifies `"simp"` via `CheckProof`, inspects `StatementID`, `BodyID`,
  `Axioms`, `Dependencies`, and `Provenance`, defines `Demo.add_zero_client` in
  an isolated `*Env`, reuses it in `Demo.add_zero_twice`, and asserts negative
  controls (`ErrRejected` on wrong proof, `ErrHasSorry` on `sorry`, zero
  leakage into parent/sibling `*Env`, `ErrStaleHandle` on released branch).
- **`examples/repair`** (`v0.5` proof repair): queries policy-verified lemmas
  via `FindLemmas` (excluding the broken target and automatically filtering out
  `sorryAx` and disallowed axioms), forks a tactic state (`StartGoal` +
  `ForkState`), runs `TryMany` with failing and candidate tactics, extracts the
  closed proof (`Extract`), and independently verifies it via `VerifyReplay`
  under `CoreAxiomPolicy()`.
