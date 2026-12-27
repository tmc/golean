open Lean Meta

namespace Inspect

def names (xs : Array Name) : Array String :=
  (xs.map toString).qsort (· < ·)

def owner (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- binderString names a binder's kind. -/
def binderString : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strict"
  | .instImplicit => "inst"
/-- constantKind names the kind of ci. -/
def constantKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

-- Postorder numbering preserves sharing in large proof terms.
partial def nodes (params : List Name) (e : Expr) : Array Json :=
  let (_, (_, rows)) := (visit e).run ({}, #[])
  rows
where
  visit (e : Expr) : StateM (Std.HashMap Expr Nat × Array Json) Nat := do
    if let some i := (← get).1[e]? then return i
    let node (k : String) (v : String) (args : Array Nat := #[]) :=
      Json.mkObj [("kind", toJson k), ("value", toJson v), ("args", toJson args)]
    -- Instantiate actual Level.param nodes before printing. A quoted name
    -- may itself contain spaces, brackets, or the name of a universe.
    let rename := fun (l : Level) => l.instantiateParams params
      ((List.range params.length).map fun i => Level.param (.mkSimple s!"$u{i}"))
    let levels := fun (s : String) => ("canonicalLevels", toJson s)
    let row ← match e with
      | .bvar i => pure (node "bvar" (toString i))
      | .fvar id => pure (node "fvar" id.name.toString)
      | .mvar id => pure (node "mvar" id.name.toString)
      | .sort l => pure (Json.mkObj [("kind", toJson "sort"), ("value", toJson (toString l)),
          ("args", Json.arr #[]), levels (toString (rename l))])
      | .const n ls => pure (Json.mkObj [("kind", toJson "const"), ("value", toJson s!"{n} {ls}"),
          ("args", Json.arr #[]), ("constant", toJson n.toString), levels (toString (ls.map rename))])
      | .app f x => do pure (node "app" "" #[← visit f, ← visit x])
      | .lam n t b bi => do pure (node "lambda" s!"{binderString bi} {n}" #[← visit t, ← visit b])
      | .forallE n t b bi => do pure (node "forall" s!"{binderString bi} {n}" #[← visit t, ← visit b])
      | .letE n t v b nd => do pure (node "let" s!"{nd} {n}" #[← visit t, ← visit v, ← visit b])
      | .lit (.natVal n) => pure (node "nat" (toString n))
      | .lit (.strVal s) => pure (node "string" s)
      | .mdata _ x => do pure (node "metadata" "" #[← visit x])
      | .proj t i x => do pure (node "proj" s!"{t} {i}" #[← visit x])
    let (m, rows) ← get
    set (m.insert e rows.size, rows.push row)
    return rows.size

def moduleDecls (env : Environment) (root : Name) : Array Name := Id.run do
  let mut decls := #[]
  for (name, _) in env.constants.map₁ do
    if owner env name == root && !name.isInternalDetail then
      decls := decls.push name
  return decls.qsort (fun a b => a.toString < b.toString)

def summary (env : Environment) (n : Name) : MetaM Json := do
  let ci ← getConstInfo n
  return Json.mkObj [
    ("name", toJson n.toString), ("module", toJson (owner env n).toString),
    ("kind", toJson (constantKind ci)), ("type", toJson (toString (← ppExpr ci.type))),
    ("axioms", toJson (names (← GoLean.axioms n)))]

def inspectOne (env : Environment) (n : Name) (includeTypeExpr : Bool) : MetaM Json := do
  let ci ← getConstInfo n
  let ax ← GoLean.axioms n
  let typeUses := ci.type.getUsedConstants
  let bodyUses := (ci.value? true).map (·.getUsedConstants) |>.getD #[]
  let mut typeDeps : NameSet := {}
  for dep in typeUses do
    for d in ← GoLean.dependencies dep do
      typeDeps := typeDeps.insert d
  let typeClosure := typeDeps.toArray.filter (· != n)
  let allClosure := (← GoLean.dependencies n).filter (· != n)
  let mut unsafeDeps := #[]
  let mut externDeps := #[]
  let mut implByDeps := #[]
  for dep in allClosure do
    if let some dci := env.constants.find? dep then
      if dci.isUnsafe then unsafeDeps := unsafeDeps.push dep
    if isExtern env dep then externDeps := externDeps.push dep
    if (Compiler.getImplementedBy? env dep).isSome then implByDeps := implByDeps.push dep
  let mut owners := []
  for dep in externDeps ++ implByDeps do
    owners := (dep.toString, toJson (owner env dep).toString) :: owners
  let (trueGoal, falseHyp, checked) ← if let .thmInfo _ := ci then
    forallTelescope ci.type fun xs goal => do
      let mut absurd := false
      for x in xs do
        if (← whnf (← inferType x)).isConstOf ``False then absurd := true
      let checked := match goal.getAppFn.constName? with
        | some (.str _ "Checked") => true
        | _ => false
      return ((← whnf goal).isConstOf ``True, absurd, checked)
    else pure (false, false, false)
  let typeExprJson := if includeTypeExpr then toJson (nodes ci.levelParams ci.type) else Json.null
  return Json.mkObj [
    ("name", toJson n.toString),
    ("module", toJson (owner env n).toString),
    ("kind", toJson (constantKind ci)),
    ("type", toJson (toString (← ppExpr ci.type))),
    ("universes", toJson (ci.levelParams.map toString)),
    ("typeExpr", typeExprJson),
    ("axioms", toJson (names ax)),
    ("typeUses", toJson (names typeUses)),
    ("bodyUses", toJson (names bodyUses)),
    ("transitiveDeps", toJson (names allClosure)),
    ("typeTransitiveDeps", toJson (names typeClosure)),
    ("unsafe", toJson ci.isUnsafe),
    ("extern", toJson (isExtern env n)),
    ("implementedBy", toJson ((Compiler.getImplementedBy? env n).map toString)),
    ("unsafeDeps", toJson (names unsafeDeps)),
    ("dependencyModules", Json.mkObj owners),
    ("trueConclusion", toJson trueGoal),
    ("falseHypothesis", toJson falseHyp),
    ("checkedConclusion", toJson checked),
    ("externDeps", toJson (names externDeps)),
    ("implementedByDeps", toJson (names implByDeps))]

def query (env : Environment) (root n : Name) (withUsers : Bool := true) : MetaM Json := do
  if n.isAnonymous then
    return Json.mkObj [("names", toJson (names (moduleDecls env root)))]
  let ci ← getConstInfo n
  let ax ← GoLean.axioms n
  let mut users := #[]
  if withUsers then
    for (name, info) in env.constants.map₁ do
      if info.type.getUsedConstants.contains n ||
         ((info.value? true).map (·.getUsedConstants.contains n) |>.getD false) then
        users := users.push name
  let body := ci.value? true
  return Json.mkObj [
    ("name", toJson n.toString), ("module", toJson (owner env n).toString),
    ("kind", toJson (constantKind ci)), ("type", toJson (toString (← ppExpr ci.type))),
    ("universes", toJson (ci.levelParams.map toString)),
    ("typeExpr", toJson (nodes ci.levelParams ci.type)), ("body", toJson (body.map (nodes ci.levelParams))),
    ("typeUses", toJson (names ci.type.getUsedConstants)),
    ("bodyUses", toJson (names (body.map (·.getUsedConstants) |>.getD #[]))),
    ("users", toJson (names users)), ("axioms", toJson (names ax)),
    ("unsafe", toJson ci.isUnsafe), ("extern", toJson (isExtern env n)),
    ("implementedBy", toJson ((Compiler.getImplementedBy? env n).map toString))]

def parse (s : String) : IO Name := do
  let some n := Syntax.decodeNameLit ("`" ++ s) | throw <| .userError s!"invalid name {s}"
  return n

-- Project imports provide declarations and data for type printing and
-- dependency checks. Keep the allowlist in sync with the queries below.
def dataExtensions : List Name := [
  -- names
  `Lean.protectedExt, `Lean.namespacesExt, `Lean.aliasExtension, `Lean.privateConstKindsExt,
  `Lean.declRangeExt, `Lean.auxRecExt, `Lean.sparseCasesOnExt, `Lean.noConfusionExt,
  -- structures, instances, matches and coercions
  `Lean.classExtension, `Lean.projectionFnInfoExt, `Lean.auxParentProjInfoExt, `Lean.structureExt,
  `Lean.Meta.instanceExtension, `Lean.Meta.instanceExtension.moduleSummary,
  `Lean.Meta.Match.Extension.extension, `Lean.Meta.matcherLikeExt, `Lean.Meta.sparseCasesOnInfoExt,
  `Lean.Meta.coeExt, `Lean.Meta.coeDeclAttr, `reducibilityCore, `reducibilityExtra,
  `Lean.ppNoDotAttr, `Lean.ppUsingAnonymousConstructorAttr,
  -- compiled overrides
  `Lean.externAttr, `Lean.Compiler.implementedByAttr, `Lean.Compiler.CSimp.ext]

-- Lean 4.29 used one flat array. Later releases group oleans and IR.
def dataArtifact (file : System.FilePath) : ImportArtifacts := by
  first | exact ⟨#[#[file]]⟩ | exact ⟨#[file]⟩

-- Discover the entire import closure without running extensions. Reimport
-- each project module from a private data-only olean, without its IR,
-- initializers, parser registrations or pretty-printer hooks.
unsafe def importData (root : Name) : IO Environment := do
  let env ← importModules #[{module := root}] {} (loadExts := false)
  let core ← IO.FS.realPath ((← findSysroot) / "lib" / "lean")
  let packages := (← IO.FS.realPath (← IO.currentDir)) / ".lake" / "packages"
  IO.FS.withTempDir fun dir => do
    let mut arts : NameMap ImportArtifacts := {}
    for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
      let path ← IO.FS.realPath (← findOLean mod)
      if mod != root && (core.components.isPrefixOf path.components ||
          packages.components.isPrefixOf path.components) then continue
      let file := dir / s!"{arts.size}.olean"
      let entries := data.entries.filter fun (ext, _) =>
        dataExtensions.contains ((privateToUserName? ext).getD ext)
      saveModuleData file mod { data with isModule := false, extraConstNames := #[], entries }
      arts := arts.insert mod (dataArtifact file)
    enableInitializersExecution
    importModules env.header.imports {} (loadExts := true) (arts := arts)

def runAction (env : Environment) (mod : Name) (mode : String) (ns : List Name) (includeTypeExpr : Bool := true) : IO Json := do
  let ctx : Core.Context := { fileName := "<query>", fileMap := default, maxHeartbeats := 0 }
  let action : MetaM Json := match mode, ns with
    | "list", [] => Inspect.query env mod .anonymous
    | "lookup", [n] => Inspect.query env mod n
    | "index", [n] => Inspect.query env mod n false
    | "summary", _ => do return toJson (← ns.mapM (Inspect.summary env))
    | "inspect", [] => do
      let targets := (moduleDecls env mod).toList
      return toJson (← targets.mapM (fun n => Inspect.inspectOne env n includeTypeExpr))
    | "inspect", _ => do
      return toJson (← ns.mapM (fun n => Inspect.inspectOne env n includeTypeExpr))
    | _, _ => throwError "invalid query"
  let (data, _) ← (action.run' {} {}).toIO ctx {env}
  return data

unsafe def serveLoop (cache : IO.Ref (Option (Name × Environment))) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let line ← stdin.getLine
  if line.isEmpty then
    return
  let trimmed := line.trimAscii.toString
  let parsed ←
    try
      let j ← IO.ofExcept (Json.parse trimmed)
      let nonce ← IO.ofExcept (j.getObjValAs? String "nonce")
      pure (Except.ok (nonce, j))
    catch e =>
      pure (Except.error (toString e))
  match parsed with
  | .error err =>
    stdout.putStrLn s!"error  {(toJson err).compress}"
    stdout.flush
    return
  | .ok (nonce, j) =>
    try
      let op ← IO.ofExcept (j.getObjValAs? String "op")
      if op == "ping" then
        let ok := Json.mkObj [("ok", toJson true)]
        stdout.putStrLn s!"query {nonce} {ok.compress}"
        stdout.flush
      else
        let modStr ← IO.ofExcept (j.getObjValAs? String "module")
        let nameStrs : List String := match j.getObjValAs? (Array String) "names" with
          | .ok arr => arr.toList
          | .error _ => []
        let includeTypeExpr : Bool := match j.getObjValAs? Bool "includeTypeExpr" with
          | .ok b => b
          | .error _ => true
        let mod ← Inspect.parse modStr
        let ns ← nameStrs.mapM Inspect.parse
        let env ← match ← cache.get with
          | some (root, env) => do
            if mod != root then throw <| .userError "worker module changed"
            pure env
          | none => do
            let env ← importData mod
            cache.set (some (mod, env))
            pure env
        let data ← runAction env mod op ns includeTypeExpr
        stdout.putStrLn s!"query {nonce} {data.compress}"
        stdout.flush
    catch e =>
      let msg := toJson (toString e)
      stdout.putStrLn s!"error {nonce} {msg.compress}"
      stdout.flush
  serveLoop cache

end Inspect

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  if args == ["--serve"] then
    Inspect.serveLoop (← IO.mkRef none)
    return
  let root :: mode :: args := args | throw <| .userError "expected module and query"
  let nonce := (← (← IO.getStdin).getLine).trimAscii.toString
  let mod ← Inspect.parse root
  let ns ← args.mapM Inspect.parse
  let env ← Inspect.importData mod
  let data ← Inspect.runAction env mod mode ns true
  IO.println s!"query {nonce} {data.compress}"
