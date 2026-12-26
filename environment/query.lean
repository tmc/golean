import Lean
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
partial def nodes (e : Expr) : Array Json :=
  let (_, (_, rows)) := (visit e).run ({}, #[])
  rows
where
  visit (e : Expr) : StateM (Std.HashMap Expr Nat × Array Json) Nat := do
    if let some i := (← get).1[e]? then return i
    let node (k : String) (v : String) (args : Array Nat := #[]) :=
      Json.mkObj [("kind", toJson k), ("value", toJson v), ("args", toJson args)]
    let row ← match e with
      | .bvar i => pure (node "bvar" (toString i))
      | .fvar id => pure (node "fvar" id.name.toString)
      | .mvar id => pure (node "mvar" id.name.toString)
      | .sort l => pure (node "sort" (toString l))
      | .const n ls => pure (node "const" s!"{n} {ls}")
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

def summary (env : Environment) (n : Name) : MetaM Json := do
  let ci ← getConstInfo n
  return Json.mkObj [
    ("name", toJson n.toString), ("module", toJson (owner env n).toString),
    ("kind", toJson (constantKind ci)), ("type", toJson (toString (← ppExpr ci.type))),
    ("axioms", toJson (names (← collectAxioms n)))]

def query (env : Environment) (root n : Name) : MetaM Json := do
  if n.isAnonymous then
    let mut decls := #[]
    for (name, _) in env.constants.map₁ do
      if owner env name == root && !name.isInternalDetail then decls := decls.push name
    return Json.mkObj [("names", toJson (names decls))]
  let ci ← getConstInfo n
  let ax ← collectAxioms n
  let mut users := #[]
  for (name, info) in env.constants.map₁ do
    if info.type.getUsedConstants.contains n ||
       ((info.value? true).map (·.getUsedConstants.contains n) |>.getD false) then
      users := users.push name
  let body := ci.value? true
  return Json.mkObj [
    ("name", toJson n.toString), ("module", toJson (owner env n).toString),
    ("kind", toJson (constantKind ci)), ("type", toJson (toString (← ppExpr ci.type))),
    ("universes", toJson (ci.levelParams.map toString)),
    ("typeExpr", toJson (nodes ci.type)), ("body", toJson (body.map nodes)),
    ("typeUses", toJson (names ci.type.getUsedConstants)),
    ("bodyUses", toJson (names (body.map (·.getUsedConstants) |>.getD #[]))),
    ("users", toJson (names users)), ("axioms", toJson (names ax)),
    ("unsafe", toJson ci.isUnsafe), ("extern", toJson (isExtern env n)),
    ("implementedBy", toJson ((Compiler.getImplementedBy? env n).map toString))]

def parse (s : String) : IO Name := do
  let some n := Syntax.decodeNameLit ("`" ++ s) | throw <| .userError s!"invalid name {s}"
  return n
end Inspect

unsafe def main (args : List String) : IO Unit := do
  let root :: mode :: args := args | throw <| .userError "expected module and query"
  let nonce := (← (← IO.getStdin).getLine).trimAscii.toString
  let mod ← Inspect.parse root
  let ns ← args.mapM Inspect.parse
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{module := mod}] {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<query>", fileMap := default, maxHeartbeats := 0 }
  let action : MetaM Json := match mode, ns with
    | "list", [] => Inspect.query env mod .anonymous
    | "lookup", [n] => Inspect.query env mod n
    | "summary", _ => do return toJson (← ns.mapM (Inspect.summary env))
    | _, _ => throwError "invalid query"
  let (data, _) ← (action.run' {} {}).toIO ctx {env}
  IO.println s!"query {nonce} {data.compress}"
