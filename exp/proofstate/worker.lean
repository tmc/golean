import Lean

open Lean Elab Tactic

namespace ProofStateWorker

def isBlank (s : String) : Bool :=
  s.all Char.isWhitespace

def indentTactic (tac : String) : String :=
  let normalized := tac.replace "\r\n" "\n"
  let lines := normalized.splitOn "\n"
  "by\n" ++ String.intercalate "\n" (lines.map fun l => "  " ++ l)

-- Synthesis Expr encoding (exact wire match with exp/synthesis/corpus.lean).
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
    diags := diags.push (Json.mkObj [("severity", toJson sev), ("message", toJson text)])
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
-- header commands (e.g. omega/simp `_proof_*` lemmas) so extracted proof terms
-- only reference constants present in the imported .olean base environment.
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
  baseEnv        : Environment
  baseOpts       : Options
  nextId         : Nat := 1
  handles        : Std.HashMap Nat Handle := {}
  ngen           : NameGenerator := { namePrefix := `_golean_ps }
  nextMacroScope : MacroScope := firstFrontendMacroScope + 1

def mkCoreCtx (opts : Options) (currNs : Name) (openDecls : List OpenDecl) : Core.Context := {
  fileName := "<proofstate>"
  fileMap := default
  options := opts
  currNamespace := currNs
  openDecls := openDecls
}

def runInTacticM (coreCtx : Core.Context) (env : Environment) (ngen : NameGenerator) (nextMacroScope : MacroScope)
    (x : TacticM α) : IO (α × NameGenerator × MacroScope) := do
  let tacCtx : Elab.Tactic.Context := { elaborator := .anonymous }
  let termCtx : Elab.Term.Context := {}
  let t : Elab.Term.TermElabM α := (x.run tacCtx).run' { goals := [] }
  let m : MetaM α := t.run' termCtx {}
  let c : CoreM α := m.run' {} {}
  let (a, coreSt) ← c.toIO coreCtx { env := env, ngen := ngen, nextMacroScope := nextMacroScope }
  return (a, coreSt.ngen, coreSt.nextMacroScope)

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

def handleStartGoal (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let stmt ← IO.ofExcept (req.getObjValAs? String "stmt")
  let header := (req.getObjValAs? String "header").toOption.getD ""
  let mut env := st.baseEnv
  let mut currNs := Name.anonymous
  let mut openDecls : List OpenDecl := []
  let mut opts := st.baseOpts
  if !isBlank header then
    let inputCtx := Parser.mkInputContext header "<header>"
    let cmdState := Elab.Command.mkState env {} opts
    let frontendState ← Elab.IO.processCommands inputCtx {} cmdState
    let cmdSt := frontendState.commandState
    let (diags, firstErr) ← encodeMessages cmdSt.messages
    if cmdSt.messages.hasErrors then
      return (st, Json.mkObj [
        ("ok", toJson false),
        ("error", toJson (firstErr.getD "header elaboration failed")),
        ("diagnostics", Json.arr diags)
      ])
    env := cmdSt.env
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

  let stmtStx ← match Parser.runParserCategory env `term stmt "<statement>" with
    | .error err =>
      return (st, Json.mkObj [
        ("ok", toJson false),
        ("error", toJson s!"parse statement: {err}"),
        ("diagnostics", Json.arr #[Json.mkObj [("severity", toJson "error"), ("message", toJson err)]])
      ])
    | .ok s => pure s

  let coreCtx := mkCoreCtx opts currNs openDecls
  let (res, ngen', mscope') ← runInTacticM coreCtx env st.ngen st.nextMacroScope do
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
      baseEnv := env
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
      ("goals", Json.arr goals),
      ("complete", toJson complete),
      ("hasSorry", toJson hasSorry),
      ("parameters", toJson levelParams.length),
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
      ("statement", Json.arr (encodeExpr allParams stmt)),
      ("proof", Json.arr (encodeExpr allParams proof))
    ]
  return ({ st with ngen := ngen', nextMacroScope := mscope' }, res)

def dispatch (st : ServerState) (req : Json) : IO (ServerState × Json) := do
  let cmd ← IO.ofExcept (req.getObjValAs? String "cmd")
  match cmd with
  | "ping" => return (st, Json.mkObj [("ok", toJson true)])
  | "start_goal" => handleStartGoal st req
  | "goals" | "restore" => handleGoals st req
  | "fork" => handleFork st req
  | "try" => handleTry st req
  | "try_many" => handleTryMany st req
  | "release" => handleRelease st req
  | "extract" => handleExtract st req
  | other => return (st, Json.mkObj [("ok", toJson false), ("error", toJson s!"unknown command {other}")])

def serve (env : Environment) (opts : Options) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut st : ServerState := { baseEnv := env, baseOpts := opts }
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let req ← IO.ofExcept (Json.parse line)
    let nonce ← IO.ofExcept (req.getObjValAs? String "nonce")
    let (st', resp) ← dispatch st req
    st := st'
    stdout.putStrLn (nonce ++ " " ++ resp.compress)
    stdout.flush

end ProofStateWorker

unsafe def main (_args : List String) : IO Unit := do
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let initLine ← (← IO.getStdin).getLine
  let initReq ← IO.ofExcept (Json.parse initLine)
  let mods ← (← IO.ofExcept (initReq.getObjValAs? (Array String) "modules")).mapM fun s => do
    let some n := Syntax.decodeNameLit ("\x60" ++ s) | throw <| .userError s!"invalid module {s}"
    pure n
  let opts ← IO.ofExcept (ProofStateWorker.parseOptions initReq)
  let env ← importModules (mods.map fun m => { module := m }) opts (loadExts := true)
  ProofStateWorker.serve env opts
