import Lean

open Lean Elab Tactic

namespace ProofWorker

def isBlank (s : String) : Bool :=
  s.all Char.isWhitespace

def indentTactic (tac : String) : String :=
  let normalized := tac.replace "\r\n" "\n"
  let lines := normalized.splitOn "\n"
  "by\n" ++ String.intercalate "\n" (lines.map fun l => "  " ++ l)

-- Wire Name / Level / Expr encoding (compatible with synthesis.Expr).
def parts : Name → Array Json
  | .anonymous => #[]
  | .str p s => (parts p).push (Json.mkObj [("text", toJson s)])
  | .num p i => (parts p).push (Json.mkObj [("text", toJson (toString i)), ("numeric", toJson true)])

def level (params : List Name) : Level → Json
  | .zero => Json.mkObj [("kind", toJson "zero")]
  | .param n => Json.mkObj [("kind", toJson "param"), ("index", toJson (params.idxOf n))]
  | .succ l => Json.mkObj [("kind", toJson "succ"), ("args", Json.arr #[level params l])]
  | .max a b => Json.mkObj [("kind", toJson "max"), ("args", Json.arr #[level params a, level params b])]
  | .imax a b => Json.mkObj [("kind", toJson "imax"), ("args", Json.arr #[level params a, level params b])]
  | .mvar _ => Json.mkObj [("kind", toJson "mvar")]

def style : BinderInfo → String
  | .default => "default"
  | .implicit => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit => "instImplicit"

partial def encodeExpr (params : List Name) (e : Expr) : Array Json :=
  let (_, (_, rows)) := (visit e).run ({}, #[])
  rows
where
  visit (e : Expr) : StateM (Std.HashMap Expr Nat × Array Json) Nat := do
    if let some i := (← get).1[e]? then return i
    let node (k : String) (fields : List (String × Json)) := Json.mkObj (("kind", toJson k) :: fields)
    let args (xs : Array Nat) := ("args", toJson xs)
    let hint (n : Name) := ("hint", toJson n.toString)
    let name (n : Name) := ("name", Json.arr (parts n))
    let row ← match e with
      | .bvar i => pure (node "bvar" [("index", toJson i)])
      | .sort l => pure (node "sort" [("levels", Json.arr #[level params l])])
      | .const n ls => pure (node "const" [name n, ("levels", toJson (ls.map (level params)))])
      | .app f x => do pure (node "app" [args #[← visit f, ← visit x]])
      | .lam n t b bi => do pure (node "lambda" [hint n, ("binder", toJson (style bi)), args #[← visit t, ← visit b]])
      | .forallE n t b bi => do pure (node "forall" [hint n, ("binder", toJson (style bi)), args #[← visit t, ← visit b]])
      | .letE n t v b nd => do pure (node "let" [hint n, ("nonDep", toJson nd), args #[← visit t, ← visit v, ← visit b]])
      | .lit (.natVal n) => pure (node "nat" [("literal", toJson (toString n))])
      | .lit (.strVal s) => pure (node "string" [("literal", toJson s)])
      | .mdata _ x => return ← visit x
      | .proj t i x => do pure (node "proj" [name t, ("index", toJson i), args #[← visit x]])
      | _ => pure (node "open" [])
    let (m, rows) ← get
    set (m.insert e rows.size, rows.push row)
    return rows.size

def readName (cs : Array Json) : Except String Name := do
  let mut n := Name.anonymous
  for c in cs do
    let s ← c.getObjValAs? String "text"
    if (c.getObjValAs? Bool "numeric").toOption.getD false then
      let some i := s.toNat? | throw "invalid numeric component"
      n := n.num i
    else
      n := n.str s
  return n

def readNameField (j : Json) (field : String := "name") : Except String Name := do
  let cs ← j.getObjValAs? (Array Json) field
  if cs.isEmpty then throw s!"empty {field}"
  readName cs

def readNameList (j : Json) (field : String) : Except String (List Name) := do
  let arr := (j.getObjValAs? (Array (Array Json)) field).toOption.getD #[]
  let mut out := []
  for cs in arr do
    let n ← readName cs
    if n.isAnonymous then throw "anonymous level parameter"
    out := out ++ [n]
  return out

partial def readLevel (params : Array Name) (j : Json) : Except String Level := do
  let a := (j.getObjValAs? (Array Json) "args").toOption.getD #[]
  match ← j.getObjValAs? String "kind" with
  | "zero" => return .zero
  | "param" =>
    let idx ← j.getObjValAs? Nat "index"
    let some p := params[idx]? | throw s!"level param index {idx} out of range"
    return .param p
  | "succ" =>
    let some l0 := a[0]? | throw "succ expects 1 arg"
    return .succ (← readLevel params l0)
  | "max" =>
    let some l0 := a[0]? | throw "max expects 2 args"
    let some l1 := a[1]? | throw "max expects 2 args"
    return .max (← readLevel params l0) (← readLevel params l1)
  | "imax" =>
    let some l0 := a[0]? | throw "imax expects 2 args"
    let some l1 := a[1]? | throw "imax expects 2 args"
    return .imax (← readLevel params l0) (← readLevel params l1)
  | other => throw s!"invalid level kind {other}"

def decodeHintName (s : String) : Name :=
  if s.isEmpty || s == "[anonymous]" then .anonymous
  else match Syntax.decodeNameLit ("\x60" ++ s) with
    | some n => n
    | none => Name.mkSimple s

def readExpr (params : Array Name) (rows : Array Json) : Except String Expr := do
  if rows.isEmpty then throw "empty expression"
  let mut nodes : Array Expr := #[]
  let getNode (nodes : Array Expr) (idx : Nat) : Except String Expr :=
    match nodes[idx]? with
    | some e => pure e
    | none => throw s!"node index {idx} out of range"
  for j in rows do
    let a := (j.getObjValAs? (Array Nat) "args").toOption.getD #[]
    let idx := (j.getObjValAs? Nat "index").toOption.getD 0
    let s := (j.getObjValAs? String "literal").toOption.getD ""
    let hintStr := (j.getObjValAs? String "hint").toOption.getD ""
    let n := decodeHintName hintStr
    let bi : BinderInfo := match (j.getObjValAs? String "binder").toOption with
      | some "implicit" => .implicit
      | some "strictImplicit" => .strictImplicit
      | some "instImplicit" => .instImplicit
      | _ => .default
    let ls ← ((j.getObjValAs? (Array Json) "levels").toOption.getD #[]).mapM (readLevel params)
    let e : Expr ← match ← j.getObjValAs? String "kind" with
      | "bvar" => pure (.bvar idx)
      | "sort" =>
        let some l0 := ls[0]? | throw "sort missing level"
        pure (.sort l0)
      | "const" =>
        let cname ← readNameField j "name"
        pure (.const cname ls.toList)
      | "app" =>
        let some i0 := a[0]? | throw "app missing fn"
        let some i1 := a[1]? | throw "app missing arg"
        pure (.app (← getNode nodes i0) (← getNode nodes i1))
      | "lambda" =>
        let some i0 := a[0]? | throw "lambda missing type"
        let some i1 := a[1]? | throw "lambda missing body"
        pure (.lam n (← getNode nodes i0) (← getNode nodes i1) bi)
      | "forall" =>
        let some i0 := a[0]? | throw "forall missing type"
        let some i1 := a[1]? | throw "forall missing body"
        pure (.forallE n (← getNode nodes i0) (← getNode nodes i1) bi)
      | "let" =>
        let some i0 := a[0]? | throw "let missing type"
        let some i1 := a[1]? | throw "let missing value"
        let some i2 := a[2]? | throw "let missing body"
        let nd := (j.getObjValAs? Bool "nonDep").toOption.getD false
        pure (.letE n (← getNode nodes i0) (← getNode nodes i1) (← getNode nodes i2) nd)
      | "nat" =>
        let some v := s.toNat? | throw "bad natural literal"
        pure (mkRawNatLit v)
      | "string" => pure (mkStrLit s)
      | "proj" =>
        let pname ← readNameField j "name"
        let some i0 := a[0]? | throw "proj missing struct"
        pure (.proj pname idx (← getNode nodes i0))
      | other => throw s!"invalid node kind {other}"
    nodes := nodes.push e
  match nodes.back? with
  | some root =>
    if root.hasLooseBVars then throw "expression has loose bound variables"
    if root.hasFVar then throw "expression has free variables"
    if root.hasExprMVar || root.hasLevelMVar then throw "expression has metavariables"
    return root
  | none => throw "empty expression"

def severityStr : MessageSeverity → String
  | .error => "error"
  | .warning => "warning"
  | .information => "info"

def encodeMessages (log : MessageLog) : IO (Array Json × Option String) := do
  let mut diags : Array Json := #[]
  let mut firstErr : Option String := none
  for m in log.toList do
    let text ← m.data.toString
    let sev := severityStr m.severity
    if m.severity == .error && firstErr.isNone then
      firstErr := some text
    let mut fields : List (String × Json) := [
      ("severity", toJson sev),
      ("message", toJson text)
    ]
    if !m.fileName.isEmpty then
      fields := ("file", toJson m.fileName) :: fields
    if m.pos.line > 0 then
      fields := ("line", toJson m.pos.line) :: ("column", toJson m.pos.column) :: fields
    if let some ep := m.endPos then
      fields := ("endLine", toJson ep.line) :: ("endColumn", toJson ep.column) :: fields
    diags := diags.push (Json.mkObj fields)
  return (diags, firstErr)

def defaultLevelMVars (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if !e.hasLevelMVar then return e
  let mvars := (collectLevelMVars {} e).result
  for lmvar in mvars do
    if !(← isLevelMVarAssigned lmvar) then
      assignLevelMVar lmvar .zero
  instantiateMVars e

-- Inline auxiliary theorems/definitions created during tactic elaboration or
-- header commands so extracted proof terms only reference constants present in
-- the base imported .olean environment.
partial def inlineLocalConsts (baseEnv curEnv : Environment) (e : Expr) : Expr :=
  go 64 e
where
  go (fuel : Nat) (e : Expr) : Expr :=
    if fuel == 0 then e
    else
      e.replace fun sub =>
        match sub with
        | .const n ls =>
          if baseEnv.contains n then none
          else match curEnv.find? n with
            | some ci =>
              match ci.value? true with
              | some val =>
                let inst := val.instantiateLevelParams ci.levelParams ls
                some (go (fuel - 1) inst)
              | none => none
            | none => none
        | _ => none

-- Pure environment dependency & axiom collection (works in both kernel and elab modes).
def collectDepsAndAxioms (env : Environment) (roots : List Name) : Except String (Array String × Array String) := do
  let env := env.setExporting false
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut deps : NameSet := {}
  let mut todo := roots
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw s!"missing dependency {n}"
    if let .axiomInfo _ := ci then
      axioms := axioms.insert n
    else
      deps := deps.insert n
    for dep in ci.type.getUsedConstants do todo := dep :: todo
    if let some body := ci.value? true then
      for dep in body.getUsedConstants do todo := dep :: todo
    if let .inductInfo ind := ci then
      todo := ind.ctors ++ todo
  let axNames := (axioms.toArray.map toString).qsort (· < ·)
  let depNames := (deps.toArray.map toString).qsort (· < ·)
  return (depNames, axNames)

def collectExprDepsAndAxioms (env : Environment) (e : Expr) : Except String (Array String × Array String) :=
  collectDepsAndAxioms env e.getUsedConstants.toList

def constantKind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def addDeclCompat (env : Environment) (decl : Declaration) : Except Kernel.Exception Environment := by
  first
  | exact env.addDeclCore 0 4096 decl none
  | exact env.addDeclCore 0 decl none

def collectGoalMVars (target : Expr) (lctx : LocalContext) : MetaM (Array String) := do
  let mut seen : NameSet := {}
  let mut out : Array String := #[]
  let mut ids ← Meta.getMVars target
  for ldecl in lctx do
    if ldecl.isImplementationDetail then continue
    ids := ids ++ (← Meta.getMVars (← instantiateMVars ldecl.type))
    if let some val := ldecl.value? then
      ids := ids ++ (← Meta.getMVars (← instantiateMVars val))
  for m in ids do
    if !(← m.isAssigned) && !seen.contains m.name then
      seen := seen.insert m.name
      out := out.push m.name.toString
  return out

def inspectGoal (mvarId : MVarId) : MetaM Json :=
  mvarId.withContext do
    let decl ← mvarId.getDecl
    let lctx ← getLCtx
    let mut hyps : Array Json := #[]
    for ldecl in lctx do
      if ldecl.isImplementationDetail then continue
      let tyStr := (← Meta.ppExpr (← instantiateMVars ldecl.type)).pretty
      let mut fields : List (String × Json) := [
        ("fvarId", toJson ldecl.fvarId.name.toString),
        ("userName", toJson ldecl.userName.toString),
        ("type", toJson tyStr)
      ]
      if let some val := ldecl.value? then
        let valStr := (← Meta.ppExpr (← instantiateMVars val)).pretty
        fields := fields ++ [("value", toJson valStr), ("isLet", toJson true)]
      hyps := hyps.push (Json.mkObj fields)
    let targetExpr ← instantiateMVars decl.type
    let targetStr := (← Meta.ppExpr targetExpr).pretty
    let mvars ← collectGoalMVars targetExpr lctx
    let tag := if decl.userName.isAnonymous then "" else decl.userName.toString
    return Json.mkObj [
      ("mvarId", toJson mvarId.name.toString),
      ("tag", toJson tag),
      ("target", toJson targetStr),
      ("hyps", Json.arr hyps),
      ("mvars", toJson mvars)
    ]

def inspectState (rootMVar : MVarId) : TacticM (Array Json × Bool × Bool) := do
  let goals ← getGoals
  let mut goalObjs : Array Json := #[]
  for g in goals do
    goalObjs := goalObjs.push (← inspectGoal g)
  let proof ← instantiateMVars (.mvar rootMVar)
  return (goalObjs, goals.isEmpty, proof.hasSorry)

structure Handle where
  baseEnv     : Environment
  saved       : Elab.Tactic.SavedState
  rootMVar    : MVarId
  stmtExpr    : Expr
  levelParams : List Name
  currNs      : Name
  openDecls   : List OpenDecl
  opts        : Options

structure ServerState where
  kernelOnly     : Bool := false
  baseEnv        : Environment
  baseOpts       : Options
  nextEnvId      : Nat := 1
  envs           : Std.HashMap Nat Environment := {}
  nextId         : Nat := 1
  handles        : Std.HashMap Nat Handle := {}
  ngen           : NameGenerator := { namePrefix := `_golean_pw }
  nextMacroScope : MacroScope := firstFrontendMacroScope + 1

def resolveEnv (st : ServerState) (req : Json) : Except String Environment := do
  let eid := (req.getObjValAs? Nat "envHandle").toOption.getD 0
  if eid == 0 then
    return st.baseEnv
  match st.envs[eid]? with
  | some env => return env
  | none => throw "unknown environment handle"

def mkCoreCtx (opts : Options) (currNs : Name) (openDecls : List OpenDecl) : Core.Context := {
  fileName := "<proofworker>"
  fileMap := default
  options := opts
  currNamespace := currNs
  openDecls := openDecls
}

def runInCoreM (coreCtx : Core.Context) (env : Environment) (ngen : NameGenerator) (nextMacroScope : MacroScope)
    (x : CoreM α) : IO (α × NameGenerator × MacroScope) := do
  let (a, coreSt) ← x.toIO coreCtx { env := env, ngen := ngen, nextMacroScope := nextMacroScope }
  return (a, coreSt.ngen, coreSt.nextMacroScope)

def runInMetaM (coreCtx : Core.Context) (env : Environment) (ngen : NameGenerator) (nextMacroScope : MacroScope)
    (x : MetaM α) : IO (α × NameGenerator × MacroScope) := do
  let m : CoreM α := Meta.MetaM.run' x
  runInCoreM coreCtx env ngen nextMacroScope m

def runInTacticM (coreCtx : Core.Context) (env : Environment) (ngen : NameGenerator) (nextMacroScope : MacroScope)
    (x : TacticM α) : IO (α × NameGenerator × MacroScope) := do
  let tacCtx : Elab.Tactic.Context := { elaborator := .anonymous }
  let termCtx : Elab.Term.Context := {}
  let t : Elab.Term.TermElabM α := (x.run tacCtx).run' { goals := [] }
  let m : MetaM α := t.run' termCtx {}
  runInMetaM coreCtx env ngen nextMacroScope m

def parseOptions (j : Json) : Except String Options := do
  let mut opts := Options.empty
  let arr := (j.getObjValAs? (Array Json) "options").toOption.getD #[]
  for item in arr do
    let k ← item.getObjValAs? String "key"
    let v ← item.getObjValAs? String "value"
    let some n := Syntax.decodeNameLit ("\x60" ++ k) | throw s!"invalid option name {k}"
    if v == "true" then
      opts := opts.set n (DataValue.ofBool true)
    else if v == "false" then
      opts := opts.set n (DataValue.ofBool false)
    else if let some nat := v.toNat? then
      opts := opts.set n (DataValue.ofNat nat)
    else
      opts := opts.set n (DataValue.ofString v)
  return opts

def toTransparency (s : String) : Meta.TransparencyMode :=
  match s with
  | "reducible" => .reducible
  | "all" => .all
  | "opaque" => .none
  | _ => .default

def ownerModule (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some i =>
    match env.header.moduleNames[i.toNat]? with
    | some m => m.toString
    | none => ""
  | none => "<local>"

def classifyAxiom (name : String) : String :=
  if name == "propext" || name == "Classical.choice" || name == "Quot.sound" then "core"
  else if name == "sorryAx" then "sorry"
  else if name == "Lean.ofReduceBool" || name == "Lean.trustCompiler" || (name.splitOn "._native.").length > 1 then "compiler"
  else "custom"

structure PolicySpec where
  allowCore : Bool
  allowCompiler : Bool
  allowCustom : Array String

def parsePolicy (j : Json) : PolicySpec :=
  match j.getObjVal? "policy" with
  | .error _ => { allowCore := true, allowCompiler := false, allowCustom := #[] }
  | .ok p =>
    {
      allowCore := (p.getObjValAs? Bool "allowCore").toOption.getD false
      allowCompiler := (p.getObjValAs? Bool "allowCompiler").toOption.getD false
      allowCustom := (p.getObjValAs? (Array String) "allowCustom").toOption.getD #[]
    }

def policyDisallowed (p : PolicySpec) (axioms : Array String) : Array String := Id.run do
  let mut bad : Array String := #[]
  for ax in axioms do
    let allowed := match classifyAxiom ax with
      | "sorry" => false
      | "core" => p.allowCore
      | "compiler" => p.allowCompiler
      | _ => p.allowCustom.contains ax
    if !allowed && !bad.contains ax then
      bad := bad.push ax
  return bad.qsort (· < ·)

def allLevelParams (base : List Name) (e : Expr) : List Name :=
  let ps := (collectLevelParams {} e).params.toList
  let extra := ps.filter fun p => !base.contains p
  base ++ extra

def encodeDeclInfo (env : Environment) (n : Name) (prettyType : String) (diags : Array Json) : Except String Json := do
  let env' := env.setExporting false
  let some ci := env'.find? n | throw s!"declaration {n} not found"
  let (deps, axioms) ← collectDepsAndAxioms env' [n]
  let lps := ci.levelParams
  let val? := ci.value? true
  let mut fields : List (String × Json) := [
    ("ok", toJson true),
    ("name", Json.arr (parts n)),
    ("kind", toJson (constantKind ci)),
    ("module", toJson (ownerModule env' n)),
    ("universes", toJson (lps.map parts)),
    ("type", Json.arr (encodeExpr lps ci.type)),
    ("prettyType", toJson prettyType),
    ("hasValue", toJson val?.isSome),
    ("axioms", toJson axioms),
    ("dependencies", toJson deps),
    ("unsafe", toJson ci.isUnsafe),
    ("diagnostics", Json.arr diags)
  ]
  if let some val := val? then
    fields := ("value", Json.arr (encodeExpr lps val)) :: fields
  return Json.mkObj fields

def handleEnvFork (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let env ← match resolveEnv st req with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("stale", toJson true), ("error", toJson err)])
  let newId := st.nextEnvId
  let st' := { st with nextEnvId := newId + 1, envs := st.envs.insert newId env }
  return (st', Json.mkObj [("ok", toJson true), ("envHandle", toJson newId)])

def handleEnvRelease (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let ids ← IO.ofExcept (req.getObjValAs? (Array Nat) "envHandles")
  let mut envs := st.envs
  for eid in ids do
    if eid != 0 then
      envs := envs.erase eid
  return ({ st with envs := envs }, Json.mkObj [("ok", toJson true)])

def handleEnvLookup (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let env ← match resolveEnv st req with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("stale", toJson true), ("error", toJson err)])
  let name ← match readNameField req "name" with
    | .ok n => pure n
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson err)])
  let env' := env.setExporting false
  let some ci := env'.find? name
    | return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson s!"declaration {name} not found")])
  let (prettyType, ngen', mscope') ← if st.kernelOnly then
    pure ("", st.ngen, st.nextMacroScope)
  else
    runInMetaM (mkCoreCtx st.baseOpts .anonymous []) env st.ngen st.nextMacroScope do
      tryCatchRuntimeEx
        (do return (← Meta.ppExpr ci.type).pretty)
        (fun _ => pure "")
  let st' := { st with ngen := ngen', nextMacroScope := mscope' }
  match encodeDeclInfo env name prettyType #[] with
  | .ok j => return (st', j)
  | .error err => return (st', Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson err)])

def handleParseExpr (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let env ← match resolveEnv st req with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("stale", toJson true), ("error", toJson err)])
  let src ← IO.ofExcept (req.getObjValAs? String "src")
  if isBlank src then
    return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson "empty expression"), ("diagnostics", Json.arr #[])])
  let stx ← match Parser.runParserCategory env `term src "<expr>" with
    | .error err =>
      return (st, Json.mkObj [
        ("ok", toJson false),
        ("rejected", toJson true),
        ("error", toJson s!"parse expression: {err}"),
        ("diagnostics", Json.arr #[Json.mkObj [("severity", toJson "error"), ("message", toJson err)]])
      ])
    | .ok s => pure s
  let (res, ngen', mscope') ← runInTacticM (mkCoreCtx st.baseOpts .anonymous []) env st.ngen st.nextMacroScope do
    modifyThe Core.State fun s => { s with messages := {} }
    tryCatchRuntimeEx
      (do
        let e ← Elab.Term.elabTerm stx none
        Elab.Term.synthesizeSyntheticMVarsNoPostponing
        let e ← defaultLevelMVars e
        let msgs ← Core.getMessageLog
        let (diags, firstErr) ← encodeMessages msgs
        if msgs.hasErrors then
          return Except.error (firstErr.getD "expression elaboration failed", diags)
        if e.hasExprMVar || e.hasLevelMVar then
          return Except.error ("expression contains unassigned metavariables", diags)
        if e.hasFVar then
          return Except.error ("expression contains free variables", diags)
        let curEnv := (← getEnv).setExporting false
        let e := inlineLocalConsts env curEnv e
        let lps := (collectLevelParams {} e).params.toList
        return Except.ok (lps, encodeExpr lps e, diags))
      (fun e => do
        let errStr ← e.toMessageData.toString
        let (diags, _) ← encodeMessages (← Core.getMessageLog)
        return Except.error (errStr, diags))
  let st' := { st with ngen := ngen', nextMacroScope := mscope' }
  match res with
  | .error (errMsg, diags) =>
    return (st', Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson errMsg), ("diagnostics", Json.arr diags)])
  | .ok (lps, encoded, diags) =>
    return (st', Json.mkObj [
      ("ok", toJson true),
      ("levelParams", toJson (lps.map parts)),
      ("expr", Json.arr encoded),
      ("diagnostics", Json.arr diags)
    ])

def handlePrettyPrint (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let env ← match resolveEnv st req with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("stale", toJson true), ("error", toJson err)])
  let lps ← match readNameList req "levelParams" with
    | .ok ps => pure ps
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson err)])
  let exprRows ← IO.ofExcept (req.getObjValAs? (Array Json) "expr")
  let e ← match readExpr lps.toArray exprRows with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson err)])
  let (res, ngen', mscope') ← runInMetaM (mkCoreCtx st.baseOpts .anonymous []) env st.ngen st.nextMacroScope do
    tryCatchRuntimeEx
      (do
        let fmt ← Meta.ppExpr e
        return Except.ok fmt.pretty)
      (fun err => do return Except.error (← err.toMessageData.toString))
  let st' := { st with ngen := ngen', nextMacroScope := mscope' }
  match res with
  | .ok s => return (st', Json.mkObj [("ok", toJson true), ("text", toJson s)])
  | .error err => return (st', Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson err)])

def handleInferType (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let env ← match resolveEnv st req with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("stale", toJson true), ("error", toJson err)])
  let lps ← match readNameList req "levelParams" with
    | .ok ps => pure ps
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson err)])
  let exprRows ← IO.ofExcept (req.getObjValAs? (Array Json) "expr")
  let e ← match readExpr lps.toArray exprRows with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson err)])
  let mode := (req.getObjValAs? String "mode").toOption.getD "kernel"
  if mode == "kernel" then
    match Kernel.check env {} e with
    | .error ex =>
      let msg ← (ex.toMessageData st.baseOpts).toString
      return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson msg)])
    | .ok ty =>
      let outParams := allLevelParams lps ty
      return (st, Json.mkObj [
        ("ok", toJson true),
        ("levelParams", toJson (outParams.map parts)),
        ("expr", Json.arr (encodeExpr outParams ty))
      ])
  else
    if st.kernelOnly then
      return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson "meta mode unavailable in kernel-only worker")])
    let red := toTransparency ((req.getObjValAs? String "reducibility").toOption.getD "default")
    let (res, ngen', mscope') ← runInMetaM (mkCoreCtx st.baseOpts .anonymous []) env st.ngen st.nextMacroScope do
      tryCatchRuntimeEx
        (do
          let ty ← Meta.withTransparency red (Meta.inferType e)
          let ty ← instantiateMVars ty
          return Except.ok ty)
        (fun err => do return Except.error (← err.toMessageData.toString))
    let st' := { st with ngen := ngen', nextMacroScope := mscope' }
    match res with
    | .error err => return (st', Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson err)])
    | .ok ty =>
      let outParams := allLevelParams lps ty
      return (st', Json.mkObj [
        ("ok", toJson true),
        ("levelParams", toJson (outParams.map parts)),
        ("expr", Json.arr (encodeExpr outParams ty))
      ])

def handleWHNF (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let env ← match resolveEnv st req with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("stale", toJson true), ("error", toJson err)])
  let lps ← match readNameList req "levelParams" with
    | .ok ps => pure ps
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson err)])
  let exprRows ← IO.ofExcept (req.getObjValAs? (Array Json) "expr")
  let e ← match readExpr lps.toArray exprRows with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson err)])
  let mode := (req.getObjValAs? String "mode").toOption.getD "kernel"
  if mode == "kernel" then
    match Kernel.check env {} e with
    | .error ex =>
      let msg ← (ex.toMessageData st.baseOpts).toString
      return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson msg)])
    | .ok _ =>
      match Kernel.whnf env {} e with
      | .error ex =>
        let msg ← (ex.toMessageData st.baseOpts).toString
        return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson msg)])
      | .ok out =>
        let outParams := allLevelParams lps out
        return (st, Json.mkObj [
          ("ok", toJson true),
          ("levelParams", toJson (outParams.map parts)),
          ("expr", Json.arr (encodeExpr outParams out))
        ])
  else
    if st.kernelOnly then
      return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson "meta mode unavailable in kernel-only worker")])
    let red := toTransparency ((req.getObjValAs? String "reducibility").toOption.getD "default")
    let (res, ngen', mscope') ← runInMetaM (mkCoreCtx st.baseOpts .anonymous []) env st.ngen st.nextMacroScope do
      tryCatchRuntimeEx
        (do
          let _ ← Meta.inferType e
          let out ← Meta.withTransparency red (Meta.whnf e)
          let out ← instantiateMVars out
          return Except.ok out)
        (fun err => do return Except.error (← err.toMessageData.toString))
    let st' := { st with ngen := ngen', nextMacroScope := mscope' }
    match res with
    | .error err => return (st', Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson err)])
    | .ok out =>
      let outParams := allLevelParams lps out
      return (st', Json.mkObj [
        ("ok", toJson true),
        ("levelParams", toJson (outParams.map parts)),
        ("expr", Json.arr (encodeExpr outParams out))
      ])

def handleIsDefEq (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let env ← match resolveEnv st req with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("stale", toJson true), ("error", toJson err)])
  let lps ← match readNameList req "levelParams" with
    | .ok ps => pure ps
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson err)])
  let aRows ← IO.ofExcept (req.getObjValAs? (Array Json) "a")
  let bRows ← IO.ofExcept (req.getObjValAs? (Array Json) "b")
  let a ← match readExpr lps.toArray aRows with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson err)])
  let b ← match readExpr lps.toArray bRows with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson err)])
  let mode := (req.getObjValAs? String "mode").toOption.getD "kernel"
  if mode == "kernel" then
    if let .error ex := Kernel.check env {} a then
      let msg ← (ex.toMessageData st.baseOpts).toString
      return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson msg)])
    if let .error ex := Kernel.check env {} b then
      let msg ← (ex.toMessageData st.baseOpts).toString
      return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson msg)])
    match Kernel.isDefEq env {} a b with
    | .error ex =>
      let msg ← (ex.toMessageData st.baseOpts).toString
      return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson msg)])
    | .ok eq =>
      return (st, Json.mkObj [("ok", toJson true), ("equal", toJson eq)])
  else
    if st.kernelOnly then
      return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson "meta mode unavailable in kernel-only worker")])
    let red := toTransparency ((req.getObjValAs? String "reducibility").toOption.getD "default")
    let (res, ngen', mscope') ← runInMetaM (mkCoreCtx st.baseOpts .anonymous []) env st.ngen st.nextMacroScope do
      tryCatchRuntimeEx
        (do
          let _ ← Meta.inferType a
          let _ ← Meta.inferType b
          let eq ← Meta.withTransparency red (Meta.isDefEq a b)
          return Except.ok eq)
        (fun err => do return Except.error (← err.toMessageData.toString))
    let st' := { st with ngen := ngen', nextMacroScope := mscope' }
    match res with
    | .error err => return (st', Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson err)])
    | .ok eq => return (st', Json.mkObj [("ok", toJson true), ("equal", toJson eq)])

def handleElaborate (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let env ← match resolveEnv st req with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("stale", toJson true), ("error", toJson err)])
  let src ← IO.ofExcept (req.getObjValAs? String "src")
  if isBlank src then
    return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson "empty proposition"), ("diagnostics", Json.arr #[])])
  let stx ← match Parser.runParserCategory env `term src "<prop>" with
    | .error err =>
      return (st, Json.mkObj [
        ("ok", toJson false),
        ("rejected", toJson true),
        ("error", toJson s!"parse proposition: {err}"),
        ("diagnostics", Json.arr #[Json.mkObj [("severity", toJson "error"), ("message", toJson err)]])
      ])
    | .ok s => pure s
  let (res, ngen', mscope') ← runInTacticM (mkCoreCtx st.baseOpts .anonymous []) env st.ngen st.nextMacroScope do
    modifyThe Core.State fun s => { s with messages := {} }
    tryCatchRuntimeEx
      (do
        let propExpr ← Elab.Term.elabTerm stx (some (mkSort .zero))
        Elab.Term.synthesizeSyntheticMVarsNoPostponing
        let propExpr ← defaultLevelMVars propExpr
        let msgs ← Core.getMessageLog
        let (diags, firstErr) ← encodeMessages msgs
        if msgs.hasErrors then
          return Except.error (firstErr.getD "proposition elaboration failed", diags)
        if propExpr.hasExprMVar || propExpr.hasLevelMVar then
          return Except.error ("proposition contains unassigned metavariables", diags)
        if propExpr.hasFVar then
          return Except.error ("proposition contains free variables", diags)
        let curEnv := (← getEnv).setExporting false
        let propExpr := inlineLocalConsts env curEnv propExpr
        match Kernel.check env {} propExpr with
        | .error ex =>
          let msg ← (ex.toMessageData st.baseOpts).toString
          return Except.error (msg, diags)
        | .ok ty =>
          unless (Kernel.isDefEq env {} ty (mkSort .zero)).toOption == some true do
            return Except.error ("expression is not a proposition", diags)
          let pretty ← (do return (← Meta.ppExpr propExpr).pretty)
          let lps := (collectLevelParams {} propExpr).params.toList
          return Except.ok (lps, encodeExpr lps propExpr, pretty, diags))
      (fun e => do
        let errStr ← e.toMessageData.toString
        let (diags, _) ← encodeMessages (← Core.getMessageLog)
        return Except.error (errStr, diags))
  let st' := { st with ngen := ngen', nextMacroScope := mscope' }
  match res with
  | .error (errMsg, diags) =>
    return (st', Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson errMsg), ("diagnostics", Json.arr diags)])
  | .ok (lps, encoded, pretty, diags) =>
    return (st', Json.mkObj [
      ("ok", toJson true),
      ("levelParams", toJson (lps.map parts)),
      ("expr", Json.arr encoded),
      ("prettyType", toJson pretty),
      ("diagnostics", Json.arr diags)
    ])

def elaborateAndCheckProof (env : Environment) (ngen : NameGenerator) (mscope : MacroScope)
    (baseOpts : Options) (lps : List Name) (propExpr : Expr) (proofSrc : String) :
    IO (Except (String × String × Array Json) (Expr × List Name × Array String × Array String × Array Json) × NameGenerator × MacroScope) := do
  if isBlank proofSrc then
    return (Except.error ("rejected", "empty proof script", #[]), ngen, mscope)
  let wrapped := indentTactic proofSrc
  let tacticStx ← match Parser.runParserCategory env `term wrapped "<proof>" with
    | .error err =>
      return (Except.error ("rejected", s!"parse proof: {err}", #[Json.mkObj [("severity", toJson "error"), ("message", toJson err)]]), ngen, mscope)
    | .ok stx =>
      if stx.getNumArgs < 2 then
        return (Except.error ("rejected", "invalid tactic syntax", #[]), ngen, mscope)
      pure stx[1]
  runInTacticM (mkCoreCtx baseOpts .anonymous []) env ngen mscope do
    modifyThe Core.State fun s => { s with messages := {} }
    tryCatchRuntimeEx
      (do
        let rootMVarExpr ← Meta.mkFreshExprSyntheticOpaqueMVar propExpr `main
        let rootMVar := rootMVarExpr.mvarId!
        setGoals [rootMVar]
        Elab.Tactic.evalTactic tacticStx
        Elab.Tactic.pruneSolvedGoals
        let msgs ← Core.getMessageLog
        let (diags, firstErr) ← encodeMessages msgs
        if msgs.hasErrors then
          return Except.error ("rejected", firstErr.getD "proof tactic logged an error", diags)
        let goals ← getGoals
        if !goals.isEmpty then
          return Except.error ("not_complete", "proof has unsolved goals", diags)
        let proof ← defaultLevelMVars (.mvar rootMVar)
        if proof.hasExprMVar || proof.hasLevelMVar then
          return Except.error ("not_complete", "proof contains unassigned metavariables", diags)
        let curEnv := (← getEnv).setExporting false
        let proof := inlineLocalConsts env curEnv proof
        let pParams := allLevelParams lps proof
        let mut checkName := Name.mkSimple "_golean_check_proof"
        while env.contains checkName do
          checkName := .num checkName 0
        let decl := Declaration.thmDecl {
          name := checkName
          levelParams := pParams
          type := propExpr
          value := proof
        }
        match addDeclCompat env decl with
        | .error ex =>
          let msg ← (ex.toMessageData baseOpts).toString
          return Except.error ("rejected", msg, diags)
        | .ok checkedEnv =>
          let (deps, axioms) ← match collectDepsAndAxioms checkedEnv [checkName] with
            | .ok r => pure r
            | .error err => return Except.error ("rejected", err, diags)
          return Except.ok (proof, pParams, deps, axioms, diags))
      (fun e => do
        let errStr ← e.toMessageData.toString
        let (diags, _) ← encodeMessages (← Core.getMessageLog)
        return Except.error ("rejected", errStr, diags))

def handleCheckProof (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let env ← match resolveEnv st req with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("stale", toJson true), ("error", toJson err)])
  let lps ← match readNameList req "levelParams" with
    | .ok ps => pure ps
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson err)])
  let propRows ← IO.ofExcept (req.getObjValAs? (Array Json) "prop")
  let propExpr ← match readExpr lps.toArray propRows with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("rejected", toJson true), ("error", toJson err)])
  let proofSrc ← IO.ofExcept (req.getObjValAs? String "proof")
  let policy := parsePolicy req
  let (res, ngen', mscope') ← elaborateAndCheckProof env st.ngen st.nextMacroScope st.baseOpts lps propExpr proofSrc
  let st' := { st with ngen := ngen', nextMacroScope := mscope' }
  match res with
  | .error (code, errMsg, diags) =>
    return (st', Json.mkObj [
      ("ok", toJson false),
      ("code", toJson code),
      ("error", toJson errMsg),
      ("diagnostics", Json.arr diags)
    ])
  | .ok (proof, pParams, deps, axioms, diags) =>
    let hasSorry := proof.hasSorry || axioms.contains "sorryAx"
    let violations := policyDisallowed policy axioms
    let code := if hasSorry then "has_sorry" else if !violations.isEmpty then "policy_violation" else ""
    return (st', Json.mkObj [
      ("ok", toJson (!hasSorry && violations.isEmpty)),
      ("code", toJson code),
      ("levelParams", toJson (pParams.map parts)),
      ("proof", Json.arr (encodeExpr pParams proof)),
      ("dependencies", toJson deps),
      ("axioms", toJson axioms),
      ("policyViolations", toJson violations),
      ("diagnostics", Json.arr diags)
    ])

def readDecl (j : Json) : Except String Declaration := do
  let kind ← j.getObjValAs? String "kind"
  let name ← readNameField j "name"
  let lps ← readNameList j "levelParams"
  let ty ← readExpr lps.toArray (← j.getObjValAs? (Array Json) "type")
  match kind with
  | "axiom" =>
    let isUnsafe := (j.getObjValAs? Bool "unsafe").toOption.getD false
    return .axiomDecl { name := name, levelParams := lps, type := ty, isUnsafe := isUnsafe }
  | "def" =>
    let val ← readExpr lps.toArray (← j.getObjValAs? (Array Json) "value")
    let safety : DefinitionSafety := match (j.getObjValAs? String "safety").toOption.getD "safe" with
      | "unsafe" => .unsafe
      | "partial" => .partial
      | _ => .safe
    return .defnDecl {
      name := name
      levelParams := lps
      type := ty
      value := val
      hints := .regular 0
      safety := safety
    }
  | "theorem" =>
    let val ← readExpr lps.toArray (← j.getObjValAs? (Array Json) "value")
    return .thmDecl { name := name, levelParams := lps, type := ty, value := val }
  | "opaque" =>
    let val ← readExpr lps.toArray (← j.getObjValAs? (Array Json) "value")
    let isUnsafe := (j.getObjValAs? Bool "unsafe").toOption.getD false
    return .opaqueDecl { name := name, levelParams := lps, type := ty, value := val, isUnsafe := isUnsafe }
  | other => throw s!"unsupported declaration kind {other}"

def declNameOf : Declaration → Name
  | .axiomDecl v => v.name
  | .defnDecl v => v.name
  | .thmDecl v => v.name
  | .opaqueDecl v => v.name
  | _ => .anonymous

def handleCheckOrAddDecl (st : ServerState) (req : Json) (commit : Bool) : IO (ServerState × Json) := do
  let env ← match resolveEnv st req with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("stale", toJson true), ("error", toJson err)])
  let decl ← match readDecl req with
    | .ok d => pure d
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("code", toJson "rejected"), ("error", toJson err)])
  let policy := parsePolicy req
  let newEnv ← match addDeclCompat env decl with
    | .error ex =>
      let msg ← (ex.toMessageData st.baseOpts).toString
      return (st, Json.mkObj [("ok", toJson false), ("code", toJson "rejected"), ("error", toJson msg)])
    | .ok e' => pure e'
  let dname := declNameOf decl
  let (deps, axioms) ← match collectDepsAndAxioms newEnv [dname] with
    | .ok r => pure r
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("code", toJson "rejected"), ("error", toJson err)])
  let hasSorry := axioms.contains "sorryAx"
  let violations := policyDisallowed policy axioms
  let (prettyType, st') ← if st.kernelOnly then
    pure ("", st)
  else
    let (pt, ngen', mscope') ← runInMetaM (mkCoreCtx st.baseOpts .anonymous []) newEnv st.ngen st.nextMacroScope do
      let env' := newEnv.setExporting false
      match env'.find? dname with
      | some ci => tryCatchRuntimeEx (do return (← Meta.ppExpr ci.type).pretty) (fun _ => pure "")
      | none => pure ""
    pure (pt, { st with ngen := ngen', nextMacroScope := mscope' })
  let infoJson ← match encodeDeclInfo newEnv dname prettyType #[] with
    | .ok j => pure j
    | .error err => return (st', Json.mkObj [("ok", toJson false), ("code", toJson "rejected"), ("error", toJson err)])
  let mut infoJson := infoJson
  if hasSorry then
    return (st', Json.mkObj [
      ("ok", toJson false),
      ("code", toJson "has_sorry"),
      ("error", toJson "declaration depends on sorryAx"),
      ("axioms", toJson axioms),
      ("dependencies", toJson deps),
      ("info", infoJson)
    ])
  if !violations.isEmpty then
    return (st', Json.mkObj [
      ("ok", toJson false),
      ("code", toJson "policy_violation"),
      ("error", toJson ("disallowed axioms: " ++ String.intercalate ", " violations.toList)),
      ("axioms", toJson axioms),
      ("dependencies", toJson deps),
      ("policyViolations", toJson violations),
      ("info", infoJson)
    ])
  if commit then
    let newId := st'.nextEnvId
    let st'' := { st' with nextEnvId := newId + 1, envs := st'.envs.insert newId newEnv }
    match infoJson with
    | .obj m => infoJson := .obj (m.insert "envHandle" (toJson newId))
    | _ => pure ()
    return (st'', infoJson)
  return (st', infoJson)

def handleDefineTheorem (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let env ← match resolveEnv st req with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("stale", toJson true), ("error", toJson err)])
  let thmName ← match readNameField req "name" with
    | .ok n => pure n
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("code", toJson "rejected"), ("error", toJson err)])
  if env.contains thmName then
    return (st, Json.mkObj [("ok", toJson false), ("code", toJson "rejected"), ("error", toJson s!"declaration {thmName} already exists")])
  let propSrc ← IO.ofExcept (req.getObjValAs? String "prop")
  let proofSrc ← IO.ofExcept (req.getObjValAs? String "proof")
  let policy := parsePolicy req
  if isBlank propSrc then
    return (st, Json.mkObj [("ok", toJson false), ("code", toJson "rejected"), ("error", toJson "empty proposition")])
  let stx ← match Parser.runParserCategory env `term propSrc "<prop>" with
    | .error err =>
      return (st, Json.mkObj [
        ("ok", toJson false),
        ("code", toJson "rejected"),
        ("error", toJson s!"parse proposition: {err}"),
        ("diagnostics", Json.arr #[Json.mkObj [("severity", toJson "error"), ("message", toJson err)]])
      ])
    | .ok s => pure s
  let (propRes, ngen1, mscope1) ← runInTacticM (mkCoreCtx st.baseOpts .anonymous []) env st.ngen st.nextMacroScope do
    modifyThe Core.State fun s => { s with messages := {} }
    tryCatchRuntimeEx
      (do
        let propExpr ← Elab.Term.elabTerm stx (some (mkSort .zero))
        Elab.Term.synthesizeSyntheticMVarsNoPostponing
        let propExpr ← defaultLevelMVars propExpr
        let msgs ← Core.getMessageLog
        let (diags, firstErr) ← encodeMessages msgs
        if msgs.hasErrors then
          return Except.error (firstErr.getD "proposition elaboration failed", diags)
        if propExpr.hasExprMVar || propExpr.hasLevelMVar then
          return Except.error ("proposition contains unassigned metavariables", diags)
        if propExpr.hasFVar then
          return Except.error ("proposition contains free variables", diags)
        let curEnv := (← getEnv).setExporting false
        let propExpr := inlineLocalConsts env curEnv propExpr
        match Kernel.check env {} propExpr with
        | .error ex =>
          let msg ← (ex.toMessageData st.baseOpts).toString
          return Except.error (msg, diags)
        | .ok ty =>
          unless (Kernel.isDefEq env {} ty (mkSort .zero)).toOption == some true do
            return Except.error ("expression is not a proposition", diags)
          let lps := (collectLevelParams {} propExpr).params.toList
          return Except.ok (propExpr, lps, diags))
      (fun e => do
        let errStr ← e.toMessageData.toString
        let (diags, _) ← encodeMessages (← Core.getMessageLog)
        return Except.error (errStr, diags))
  let st1 := { st with ngen := ngen1, nextMacroScope := mscope1 }
  let (propExpr, lps, propDiags) ← match propRes with
    | .error (errMsg, diags) =>
      return (st1, Json.mkObj [("ok", toJson false), ("code", toJson "rejected"), ("error", toJson errMsg), ("diagnostics", Json.arr diags)])
    | .ok v => pure v

  let (proofRes, ngen2, mscope2) ← elaborateAndCheckProof env st1.ngen st1.nextMacroScope st1.baseOpts lps propExpr proofSrc
  let st2 := { st1 with ngen := ngen2, nextMacroScope := mscope2 }
  match proofRes with
  | .error (code, errMsg, proofDiags) =>
    return (st2, Json.mkObj [
      ("ok", toJson false),
      ("code", toJson code),
      ("error", toJson errMsg),
      ("diagnostics", Json.arr (propDiags ++ proofDiags))
    ])
  | .ok (proof, pParams, _, _, proofDiags) =>
    let diags := propDiags ++ proofDiags
    let decl := Declaration.thmDecl {
      name := thmName
      levelParams := pParams
      type := propExpr
      value := proof
    }
    let newEnv ← match addDeclCompat env decl with
      | .error ex =>
        let msg ← (ex.toMessageData st2.baseOpts).toString
        return (st2, Json.mkObj [("ok", toJson false), ("code", toJson "rejected"), ("error", toJson msg), ("diagnostics", Json.arr diags)])
      | .ok e' => pure e'
    let (deps, axioms) ← match collectDepsAndAxioms newEnv [thmName] with
      | .ok r => pure r
      | .error err => return (st2, Json.mkObj [("ok", toJson false), ("code", toJson "rejected"), ("error", toJson err), ("diagnostics", Json.arr diags)])
    let hasSorry := proof.hasSorry || axioms.contains "sorryAx"
    let violations := policyDisallowed policy axioms
    if hasSorry then
      return (st2, Json.mkObj [
        ("ok", toJson false),
        ("code", toJson "has_sorry"),
        ("error", toJson "theorem depends on sorryAx"),
        ("axioms", toJson axioms),
        ("dependencies", toJson deps),
        ("diagnostics", Json.arr diags)
      ])
    if !violations.isEmpty then
      return (st2, Json.mkObj [
        ("ok", toJson false),
        ("code", toJson "policy_violation"),
        ("error", toJson ("disallowed axioms: " ++ String.intercalate ", " violations.toList)),
        ("axioms", toJson axioms),
        ("dependencies", toJson deps),
        ("policyViolations", toJson violations),
        ("diagnostics", Json.arr diags)
      ])
    let (prettyType, ngen3, mscope3) ← runInMetaM (mkCoreCtx st2.baseOpts .anonymous []) newEnv st2.ngen st2.nextMacroScope do
      tryCatchRuntimeEx (do return (← Meta.ppExpr propExpr).pretty) (fun _ => pure "")
    let st3 := { st2 with ngen := ngen3, nextMacroScope := mscope3 }
    let infoJson ← match encodeDeclInfo newEnv thmName prettyType diags with
      | .ok j => pure j
      | .error err => return (st3, Json.mkObj [("ok", toJson false), ("code", toJson "rejected"), ("error", toJson err)])
    let mut infoJson := infoJson
    let newId := st3.nextEnvId
    let st4 := { st3 with nextEnvId := newId + 1, envs := st3.envs.insert newId newEnv }
    match infoJson with
    | .obj m => infoJson := .obj (m.insert "envHandle" (toJson newId))
    | _ => pure ()
    return (st4, infoJson)

def stripForallConclusion : Expr → Expr
  | .forallE _ _ b _ => stripForallConclusion b
  | .letE _ _ _ b _ => stripForallConclusion b
  | .mdata _ x => stripForallConclusion x
  | e => e

def resultHeadName (ty : Expr) : String :=
  match (stripForallConclusion ty).getAppFn with
  | .const n _ => n.toString
  | _ => ""

def containsSubstrCI (haystack needle : String) : Bool :=
  if needle.isEmpty then false
  else
    let h := haystack.toLower
    let n := needle.toLower
    (h.splitOn n).length > 1

def tokenizeAscii (s : String) : Array String :=
  let cleaned := s.map fun c => if c.isAlphanum then c.toLower else ' '
  (cleaned.splitOn " ").filter (fun w => w.length > 1) |>.toArray

def handleFindLemmas (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let env ← match resolveEnv st req with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("stale", toJson true), ("error", toJson err)])
  let goalTarget := (req.getObjValAs? String "goalTarget").toOption.getD ""
  let headConst := (req.getObjValAs? String "headConst").toOption.getD ""
  let reqConsts := (req.getObjValAs? (Array String) "requireConsts").toOption.getD #[]
  let excludeNames := (req.getObjValAs? (Array String) "excludeNames").toOption.getD #[]
  let hyps := (req.getObjValAs? (Array String) "hyps").toOption.getD #[]
  let includeDefs := (req.getObjValAs? Bool "includeDefs").toOption.getD false
  let limit := Nat.max 1 ((req.getObjValAs? Nat "limit").toOption.getD 10)
  let policy := parsePolicy req

  let goalConsts : Array String ← match req.getObjValAs? (Array Json) "goalExpr" with
    | .ok rows =>
      if rows.isEmpty then pure #[]
      else
        let lps := (readNameList req "goalLevelParams").toOption.getD []
        match readExpr lps.toArray rows with
        | .ok ge => pure (ge.getUsedConstants.map toString)
        | .error _ => pure #[]
    | .error _ => pure #[]

  let queryTokens := Id.run do
    let mut toks := tokenizeAscii goalTarget ++ tokenizeAscii headConst
    for h in hyps do toks := toks ++ tokenizeAscii h
    for c in reqConsts do toks := toks ++ tokenizeAscii c
    return toks

  let env' := env.setExporting false
  let mut scored : Array (Float × Name × ConstantInfo × Array String) := #[]
  scored := env'.constants.fold (init := #[]) fun acc name ci => Id.run do
    if name.isInternalDetail then return acc
    let nameStr := name.toString
    if excludeNames.contains nameStr then return acc
    let isAllowedKind := match ci with
      | .thmInfo _ => true
      | .axiomInfo _ => true
      | .defnInfo _ => includeDefs
      | _ => false
    if !isAllowedKind then return acc
    if ci.isUnsafe then return acc
    let tyConsts := ci.type.getUsedConstants.map toString
    let mut missingReq := false
    for rc in reqConsts do
      if !rc.isEmpty && nameStr != rc && !tyConsts.contains rc then
        missingReq := true
    if missingReq then return acc

    let mut score : Float := 0.0
    let mut matched : Array String := #[]
    let rhead := resultHeadName ci.type
    if !headConst.isEmpty then
      if rhead == headConst then
        score := score + 5.0
        matched := matched.push s!"result_head:{rhead}"
      else if tyConsts.contains headConst then
        score := score + 2.5
        matched := matched.push s!"const:{headConst}"
      else if containsSubstrCI nameStr headConst then
        score := score + 3.0
        matched := matched.push s!"name:{headConst}"
    for gc in goalConsts do
      if rhead == gc then
        score := score + 3.5
        matched := matched.push s!"goal_head:{gc}"
      else if tyConsts.contains gc then
        score := score + 1.5
        matched := matched.push s!"goal_const:{gc}"
    let nameToks := tokenizeAscii nameStr
    for qt in queryTokens do
      if nameToks.contains qt then
        score := score + 1.0
        matched := matched.push s!"tok:{qt}"
    if score > 0.0 || !reqConsts.isEmpty then
      if let .thmInfo _ := ci then
        score := score + 0.5
      return acc.push (score, name, ci, matched)
    return acc

  let sorted := scored.qsort fun a b =>
    if a.1 != b.1 then a.1 > b.1 else a.2.1.toString < b.2.1.toString

  let maxScan := Nat.min sorted.size (Nat.max (limit * 6) 60)
  let mut hits : Array Json := #[]
  let mut curSt := st
  for i in [:maxScan] do
    if hits.size >= limit then break
    let some (score, name, ci, matched) := sorted[i]? | continue
    let (depsAxioms) := collectDepsAndAxioms env' [name]
    match depsAxioms with
    | .error _ => continue
    | .ok (_, axioms) =>
      if axioms.contains "sorryAx" then continue
      if !(policyDisallowed policy axioms).isEmpty then continue
      let (prettyType, ngen', mscope') ← runInMetaM (mkCoreCtx curSt.baseOpts .anonymous []) env curSt.ngen curSt.nextMacroScope do
        tryCatchRuntimeEx (do return (← Meta.ppExpr ci.type).pretty) (fun _ => pure "")
      curSt := { curSt with ngen := ngen', nextMacroScope := mscope' }
      let lps := ci.levelParams
      hits := hits.push (Json.mkObj [
        ("name", Json.arr (parts name)),
        ("module", toJson (ownerModule env' name)),
        ("kind", toJson (constantKind ci)),
        ("prettyType", toJson prettyType),
        ("type", Json.arr (encodeExpr lps ci.type)),
        ("axioms", toJson axioms),
        ("score", toJson score),
        ("matched", toJson matched)
      ])
  return (curSt, Json.mkObj [("ok", toJson true), ("hits", Json.arr hits)])

def handleStartGoal (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let env ← match resolveEnv st req with
    | .ok e => pure e
    | .error err => return (st, Json.mkObj [("ok", toJson false), ("stale", toJson true), ("error", toJson err)])
  let stmt ← IO.ofExcept (req.getObjValAs? String "stmt")
  let header := (req.getObjValAs? String "header").toOption.getD ""
  let mut workEnv := env
  let mut currNs := Name.anonymous
  let mut openDecls : List OpenDecl := []
  let mut opts := st.baseOpts
  if !isBlank header then
    let inputCtx := Parser.mkInputContext header "<header>"
    let cmdState := Elab.Command.mkState workEnv {} opts
    let frontendState ← Elab.IO.processCommands inputCtx {} cmdState
    let cmdSt := frontendState.commandState
    let (diags, firstErr) ← encodeMessages cmdSt.messages
    if cmdSt.messages.hasErrors then
      return (st, Json.mkObj [
        ("ok", toJson false),
        ("error", toJson (firstErr.getD "header elaboration failed")),
        ("diagnostics", Json.arr diags)
      ])
    workEnv := cmdSt.env
    let scope := cmdSt.scopes.headD { header := "" }
    currNs := scope.currNamespace
    openDecls := scope.openDecls
    opts := scope.opts

  if isBlank stmt then
    return (st, Json.mkObj [
      ("ok", toJson false),
      ("error", toJson "empty statement"),
      ("diagnostics", Json.arr #[])
    ])

  let stmtStx ← match Parser.runParserCategory workEnv `term stmt "<statement>" with
    | .error err =>
      return (st, Json.mkObj [
        ("ok", toJson false),
        ("error", toJson s!"parse statement: {err}"),
        ("diagnostics", Json.arr #[Json.mkObj [("severity", toJson "error"), ("message", toJson err)]])
      ])
    | .ok s => pure s

  let coreCtx := mkCoreCtx opts currNs openDecls
  let (res, ngen', mscope') ← runInTacticM coreCtx workEnv st.ngen st.nextMacroScope do
    modifyThe Core.State fun s => { s with messages := {} }
    tryCatchRuntimeEx
      (do
        let stmtExpr ← Elab.Term.elabType stmtStx
        Elab.Term.synthesizeSyntheticMVarsNoPostponing
        let stmtExpr ← defaultLevelMVars stmtExpr
        let msgs ← Core.getMessageLog
        let (diags, firstErr) ← encodeMessages msgs
        if msgs.hasErrors then
          return Except.error (firstErr.getD "statement elaboration failed", diags)
        if stmtExpr.hasExprMVar then
          return Except.error ("statement contains unassigned metavariables", diags)
        let curEnv := (← getEnv).setExporting false
        let inlinedStmt := inlineLocalConsts st.baseEnv curEnv stmtExpr
        let levelParams := (collectLevelParams {} inlinedStmt).params.toList
        let rootMVarExpr ← Meta.mkFreshExprSyntheticOpaqueMVar stmtExpr `main
        let rootMVar := rootMVarExpr.mvarId!
        setGoals [rootMVar]
        let saved ← Elab.Tactic.saveState
        let (goals, complete, hasSorry) ← inspectState rootMVar
        let encodedStmt := encodeExpr levelParams inlinedStmt
        return Except.ok (saved, rootMVar, stmtExpr, levelParams, goals, complete, hasSorry, encodedStmt, diags))
      (fun e => do
        let errStr ← e.toMessageData.toString
        let (diags, _) ← encodeMessages (← Core.getMessageLog)
        return Except.error (errStr, diags))

  let st := { st with ngen := ngen', nextMacroScope := mscope' }
  match res with
  | .error (errMsg, diags) =>
    return (st, Json.mkObj [
      ("ok", toJson false),
      ("error", toJson errMsg),
      ("diagnostics", Json.arr diags)
    ])
  | .ok (saved, rootMVar, stmtExpr, levelParams, goals, complete, hasSorry, encodedStmt, diags) =>
    let hid := st.nextId
    let h : Handle := {
      baseEnv := workEnv
      saved := saved
      rootMVar := rootMVar
      stmtExpr := stmtExpr
      levelParams := levelParams
      currNs := currNs
      openDecls := openDecls
      opts := opts
    }
    let st' := { st with nextId := hid + 1, handles := st.handles.insert hid h }
    return (st', Json.mkObj [
      ("ok", toJson true),
      ("handle", toJson hid),
      ("goals", toJson goals),
      ("complete", toJson complete),
      ("hasSorry", toJson hasSorry),
      ("parameters", toJson levelParams.length),
      ("levelParams", toJson (levelParams.map parts)),
      ("statement", Json.arr encodedStmt),
      ("diagnostics", Json.arr diags)
    ])

def handleGoals (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let hid ← IO.ofExcept (req.getObjValAs? Nat "handle")
  let some h := st.handles[hid]?
    | return (st, Json.mkObj [("ok", toJson false), ("error", toJson "unknown handle")])
  let coreCtx := mkCoreCtx h.opts h.currNs h.openDecls
  let ((goals, complete, hasSorry), ngen', mscope') ← runInTacticM coreCtx h.baseEnv st.ngen st.nextMacroScope do
    h.saved.restore
    inspectState h.rootMVar
  let st' := { st with ngen := ngen', nextMacroScope := mscope' }
  return (st', Json.mkObj [
    ("ok", toJson true),
    ("goals", Json.arr goals),
    ("complete", toJson complete),
    ("hasSorry", toJson hasSorry)
  ])

def handleFork (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let hid ← IO.ofExcept (req.getObjValAs? Nat "handle")
  let some h := st.handles[hid]?
    | return (st, Json.mkObj [("ok", toJson false), ("error", toJson "unknown handle")])
  let newId := st.nextId
  let st' := { st with nextId := newId + 1, handles := st.handles.insert newId h }
  return (st', Json.mkObj [
    ("ok", toJson true),
    ("handle", toJson newId)
  ])

def runSingleTactic (h : Handle) (ngen : NameGenerator) (mscope : MacroScope)
    (tac : String) (maxHb maxRec : Nat) : IO ((Option Handle × Json) × NameGenerator × MacroScope) := do
  if isBlank tac then
    return ((none, Json.mkObj [
      ("ok", toJson false),
      ("tactic", toJson tac),
      ("budgetExceeded", toJson false),
      ("heartbeats", toJson (0 : Nat)),
      ("elapsedNs", toJson (0 : Nat)),
      ("error", toJson "empty tactic"),
      ("diagnostics", Json.arr #[])
    ]), ngen, mscope)
  let coreCtx := mkCoreCtx h.opts h.currNs h.openDecls
  let wrapped := indentTactic tac
  runInTacticM coreCtx h.baseEnv ngen mscope do
    let t0 ← IO.monoNanosNow
    let hb0 ← IO.getNumHeartbeats
    h.saved.restore
    modifyThe Core.State fun s => { s with messages := {} }
    let env ← getEnv
    let tacticStx ← match Parser.runParserCategory env `term wrapped "<tactic>" with
      | .error err =>
        let hb1 ← IO.getNumHeartbeats
        let t1 ← IO.monoNanosNow
        return (none, Json.mkObj [
          ("ok", toJson false),
          ("tactic", toJson tac),
          ("budgetExceeded", toJson false),
          ("heartbeats", toJson (hb1 - hb0)),
          ("elapsedNs", toJson (t1 - t0)),
          ("error", toJson s!"parse tactic: {err}"),
          ("diagnostics", Json.arr #[Json.mkObj [("severity", toJson "error"), ("message", toJson err)]])
        ])
      | .ok stx =>
        if stx.getNumArgs < 2 then
          let hb1 ← IO.getNumHeartbeats
          let t1 ← IO.monoNanosNow
          return (none, Json.mkObj [
            ("ok", toJson false),
            ("tactic", toJson tac),
            ("budgetExceeded", toJson false),
            ("heartbeats", toJson (hb1 - hb0)),
            ("elapsedNs", toJson (t1 - t0)),
            ("error", toJson "parse tactic: invalid tactic syntax"),
            ("diagnostics", Json.arr #[])
          ])
        pure stx[1]
    Core.withCurrHeartbeats do
      withTheReader Core.Context (fun c => {
        c with
          maxHeartbeats := if maxHb > 0 then maxHb else c.maxHeartbeats
          maxRecDepth := if maxRec > 0 then maxRec else c.maxRecDepth
      }) do
        tryCatchRuntimeEx
          (do
            Elab.Tactic.evalTactic tacticStx
            Elab.Tactic.pruneSolvedGoals
            let hb1 ← IO.getNumHeartbeats
            let t1 ← IO.monoNanosNow
            let msgs ← Core.getMessageLog
            let (diags, firstErr) ← encodeMessages msgs
            if msgs.hasErrors then
              return (none, Json.mkObj [
                ("ok", toJson false),
                ("tactic", toJson tac),
                ("budgetExceeded", toJson false),
                ("heartbeats", toJson (hb1 - hb0)),
                ("elapsedNs", toJson (t1 - t0)),
                ("error", toJson (firstErr.getD "tactic logged an error")),
                ("diagnostics", Json.arr diags)
              ])
            let newSaved ← Elab.Tactic.saveState
            let (goals, complete, hasSorry) ← inspectState h.rootMVar
            let newHandle : Handle := { h with saved := newSaved }
            return (some newHandle, Json.mkObj [
              ("ok", toJson true),
              ("tactic", toJson tac),
              ("goals", Json.arr goals),
              ("complete", toJson complete),
              ("hasSorry", toJson hasSorry),
              ("budgetExceeded", toJson false),
              ("heartbeats", toJson (hb1 - hb0)),
              ("elapsedNs", toJson (t1 - t0)),
              ("diagnostics", Json.arr diags)
            ]))
          (fun e => do
            let hb1 ← IO.getNumHeartbeats
            let t1 ← IO.monoNanosNow
            let budgetExceeded := e.isMaxHeartbeat || e.isMaxRecDepth
            let errStr ← e.toMessageData.toString
            let (diags, _) ← encodeMessages (← Core.getMessageLog)
            return (none, Json.mkObj [
              ("ok", toJson false),
              ("tactic", toJson tac),
              ("budgetExceeded", toJson budgetExceeded),
              ("heartbeats", toJson (hb1 - hb0)),
              ("elapsedNs", toJson (t1 - t0)),
              ("error", toJson errStr),
              ("diagnostics", Json.arr diags)
            ]))

def attachHandle (j : Json) (hid : Nat) : Json :=
  match j with
  | .obj m => .obj (m.insert "handle" (toJson hid))
  | other => other

def handleTry (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let hid ← IO.ofExcept (req.getObjValAs? Nat "handle")
  let tac ← IO.ofExcept (req.getObjValAs? String "tactic")
  let maxHb := (req.getObjValAs? Nat "maxHeartbeats").toOption.getD 0
  let maxRec := (req.getObjValAs? Nat "maxRecDepth").toOption.getD 0
  let some h := st.handles[hid]?
    | return (st, Json.mkObj [("ok", toJson false), ("error", toJson "unknown handle")])
  let ((newH?, resJson), ngen', mscope') ← runSingleTactic h st.ngen st.nextMacroScope tac maxHb maxRec
  let st := { st with ngen := ngen', nextMacroScope := mscope' }
  match newH? with
  | some newH =>
    let newId := st.nextId
    let st' := { st with nextId := newId + 1, handles := st.handles.insert newId newH }
    return (st', Json.mkObj [("ok", toJson true), ("result", attachHandle resJson newId)])
  | none =>
    return (st, Json.mkObj [("ok", toJson true), ("result", resJson)])

def handleTryMany (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let hid ← IO.ofExcept (req.getObjValAs? Nat "handle")
  let tactics ← IO.ofExcept (req.getObjValAs? (Array String) "tactics")
  let maxHb := (req.getObjValAs? Nat "maxHeartbeats").toOption.getD 0
  let maxRec := (req.getObjValAs? Nat "maxRecDepth").toOption.getD 0
  let some h := st.handles[hid]?
    | return (st, Json.mkObj [("ok", toJson false), ("error", toJson "unknown handle")])
  let mut cur := st
  let mut results : Array Json := #[]
  for tac in tactics do
    let ((newH?, resJson), ngen', mscope') ← runSingleTactic h cur.ngen cur.nextMacroScope tac maxHb maxRec
    cur := { cur with ngen := ngen', nextMacroScope := mscope' }
    match newH? with
    | some newH =>
      let newId := cur.nextId
      cur := { cur with nextId := newId + 1, handles := cur.handles.insert newId newH }
      results := results.push (attachHandle resJson newId)
    | none =>
      results := results.push resJson
  return (cur, Json.mkObj [("ok", toJson true), ("results", Json.arr results)])

def handleRelease (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let ids ← IO.ofExcept (req.getObjValAs? (Array Nat) "handles")
  let mut handles := st.handles
  for hid in ids do
    handles := handles.erase hid
  return ({ st with handles := handles }, Json.mkObj [("ok", toJson true)])

def handleExtract (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let hid ← IO.ofExcept (req.getObjValAs? Nat "handle")
  let some h := st.handles[hid]?
    | return (st, Json.mkObj [("ok", toJson false), ("error", toJson "unknown handle")])
  let coreCtx := mkCoreCtx h.opts h.currNs h.openDecls
  let (res, ngen', mscope') ← runInTacticM coreCtx h.baseEnv st.ngen st.nextMacroScope do
    h.saved.restore
    let goals ← getGoals
    if !goals.isEmpty then
      return Json.mkObj [("ok", toJson false), ("code", toJson "not_complete"), ("error", toJson "proof state has open goals")]
    let proof ← defaultLevelMVars (.mvar h.rootMVar)
    if proof.hasSorry then
      return Json.mkObj [("ok", toJson false), ("code", toJson "has_sorry"), ("error", toJson "proof contains sorry")]
    if proof.hasExprMVar then
      return Json.mkObj [("ok", toJson false), ("code", toJson "not_complete"), ("error", toJson "proof contains unassigned metavariables")]
    let stmt ← defaultLevelMVars h.stmtExpr
    let curEnv := (← getEnv).setExporting false
    let proof := inlineLocalConsts st.baseEnv curEnv proof
    let stmt := inlineLocalConsts st.baseEnv curEnv stmt
    if proof.hasSorry then
      return Json.mkObj [("ok", toJson false), ("code", toJson "has_sorry"), ("error", toJson "proof contains sorry")]
    let sParams := (collectLevelParams {} stmt).params
    let allParams := (collectLevelParams { params := sParams } proof).params.toList
    return Json.mkObj [
      ("ok", toJson true),
      ("parameters", toJson allParams.length),
      ("levelParams", toJson (allParams.map parts)),
      ("statement", Json.arr (encodeExpr allParams stmt)),
      ("proof", Json.arr (encodeExpr allParams proof))
    ]
  return ({ st with ngen := ngen', nextMacroScope := mscope' }, res)

def dispatch (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let cmd ← IO.ofExcept (req.getObjValAs? String "cmd")
  if st.kernelOnly then
    match cmd with
    | "ping" => return (st, Json.mkObj [("ok", toJson true)])
    | "env_fork" => handleEnvFork st req
    | "env_release" => handleEnvRelease st req
    | "env_lookup" => handleEnvLookup st req
    | "infer_type" => handleInferType st req
    | "whnf" => handleWHNF st req
    | "is_def_eq" => handleIsDefEq st req
    | "check_decl" => handleCheckOrAddDecl st req false
    | "add_decl" => handleCheckOrAddDecl st req true
    | other => return (st, Json.mkObj [("ok", toJson false), ("code", toJson "rejected"), ("error", toJson s!"command {other} unavailable in kernel mode")])
  else
    match cmd with
    | "ping" => return (st, Json.mkObj [("ok", toJson true)])
    | "env_fork" => handleEnvFork st req
    | "env_release" => handleEnvRelease st req
    | "env_lookup" => handleEnvLookup st req
    | "parse_expr" => handleParseExpr st req
    | "pretty_print" => handlePrettyPrint st req
    | "infer_type" => handleInferType st req
    | "whnf" => handleWHNF st req
    | "is_def_eq" => handleIsDefEq st req
    | "elaborate" => handleElaborate st req
    | "check_proof" => handleCheckProof st req
    | "check_decl" => handleCheckOrAddDecl st req false
    | "add_decl" => handleCheckOrAddDecl st req true
    | "define_theorem" => handleDefineTheorem st req
    | "find_lemmas" => handleFindLemmas st req
    | "start_goal" => handleStartGoal st req
    | "goals" | "restore" => handleGoals st req
    | "fork" => handleFork st req
    | "try" => handleTry st req
    | "try_many" => handleTryMany st req
    | "release" => handleRelease st req
    | "extract" => handleExtract st req
    | other => return (st, Json.mkObj [("ok", toJson false), ("error", toJson s!"unknown command {other}")])

def serve (env : Environment) (opts : Options) (kernelOnly : Bool) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut st : ServerState := { kernelOnly := kernelOnly, baseEnv := env, baseOpts := opts }
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let req ← IO.ofExcept (Json.parse line)
    let nonce ← IO.ofExcept (req.getObjValAs? String "nonce")
    let (st', resp) ← dispatch st req
    st := st'
    stdout.putStrLn (nonce ++ " " ++ resp.compress)
    stdout.flush

end ProofWorker

unsafe def main (args : List String) : IO Unit := do
  let kernelOnly := args.contains "--kernel"
  if !kernelOnly then
    enableInitializersExecution
  initSearchPath (← findSysroot)
  let initLine ← (← IO.getStdin).getLine
  let initReq ← IO.ofExcept (Json.parse initLine)
  let mods ← (← IO.ofExcept (initReq.getObjValAs? (Array String) "modules")).mapM fun s => do
    let some n := Syntax.decodeNameLit ("\x60" ++ s) | throw <| .userError s!"invalid module {s}"
    pure n
  let opts ← IO.ofExcept (ProofWorker.parseOptions initReq)
  let env ← importModules (mods.map fun m => { module := m }) opts (loadExts := !kernelOnly)
  let env := if kernelOnly then env.setExporting false else env
  ProofWorker.serve env opts kernelOnly
