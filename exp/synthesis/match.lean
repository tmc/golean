
open Elab Meta

def parseName (s : String) : IO Name := do
  let some n := Syntax.decodeNameLit ("\x60" ++ s) | throw <| .userError s!"invalid name {s}"
  unless n.toString == s do throw <| .userError s!"noncanonical name {s}"
  return n

def proposition (env : Environment) (text : String) : IO Expr := do
  let stx ← IO.ofExcept (Parser.runParserCategory env `term text)
  let ctx : Core.Context := { fileName := "<expected>", fileMap := default }
  let action : Term.TermElabM Expr := do
    let e ← Term.elabTerm stx (some (mkSort .zero))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let (e, state) ← ((action.run' {}).run' {}).toIO ctx {env}
  if state.messages.hasErrors || e.hasMVar || e.hasFVar || e.hasSorry then
    throw <| .userError "expected a closed proposition without errors or placeholders"
  -- Elaboration can introduce helpers for a match. Never resolve those
  -- names against the candidate or extend the trusted import environment.
  let .ok ty := Kernel.check env {} e | do
    for n in e.getUsedConstants do
      if (env.find? n).isNone && (state.env.find? n).isSome then
        throw <| .userError s!"expected proposition uses fresh auxiliary {n}; define it in a trusted import"
    throw <| .userError "ill-typed expected proposition"
  unless (Kernel.isDefEq env {} ty (mkSort .zero)).toOption == some true do
    throw <| .userError "expected a proposition"
  return e

unsafe def compareTheorem (req : Json) : IO Json := do
  let mod ← parseName (← IO.ofExcept (req.getObjValAs? String "module"))
  let name ← parseName (← IO.ofExcept (req.getObjValAs? String "theorem"))
  let imports ← (← IO.ofExcept (req.getObjValAs? (Array String) "imports")).mapM parseName
  let trusted := imports.map fun m => ({module := m} : Import)
  -- Check the full import closure before running trusted initializers.
  let deps ← importModules trusted {} (loadExts := false)
  if deps.header.moduleNames.contains mod then
    throw <| .userError s!"expected imports include {mod}"
  enableInitializersExecution
  let isolated ← importModules trusted {} (loadExts := true)
  let expected ← proposition isolated (← IO.ofExcept (req.getObjValAs? String "expected"))
  let env ← importModules #[{module := mod}] {} (loadExts := false)
  let env := env.setExporting false
  for m in imports do
    unless env.header.moduleNames.contains m do throw <| .userError s!"missing import {m}"
  let some i := env.getModuleIdxFor? name | throw <| .userError s!"unknown theorem {name}"
  unless env.header.moduleNames[i.toNat]! == mod do throw <| .userError s!"{name} is not from {mod}"
  let some (.thmInfo thm) := env.find? name | throw <| .userError s!"{name} is not a theorem"
  unless thm.levelParams.isEmpty do throw <| .userError "expected a monomorphic theorem"
  let .ok same := Kernel.isDefEq env {} thm.type expected | throw <| .userError "kernel comparison failed"
  let ctx : Core.Context := { fileName := "<theorem>", fileMap := default }
  let (axs, _) ← ((GoLean.axioms name).run' {}).toIO ctx {env}
  let paths ← env.header.moduleNames.mapM fun m => do
    let path ← IO.FS.realPath (← findOLean m)
    pure (m.toString, toJson path.toString)
  return Json.mkObj [
    ("defEq", toJson same), ("statement", Json.arr (encode [] thm.type)),
    ("expected", Json.arr (encode [] expected)), ("paths", Json.mkObj paths.toList),
    ("axioms", toJson ((axs.map toString).qsort (· < ·)))]

end Corpus

unsafe def main (args : List String) : IO Unit := do
  let [path] := args | throw <| .userError "missing output"
  initSearchPath (← findSysroot)
  let req ← IO.ofExcept (Json.parse (← (← IO.getStdin).getLine))
  let result ← Corpus.compareTheorem (← IO.ofExcept (req.getObjVal? "match"))
  IO.FS.writeFile path result.compress
  IO.println 1
