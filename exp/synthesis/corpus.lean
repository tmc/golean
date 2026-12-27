
open Lean

namespace Corpus

-- Name components are tagged to distinguish string "2" from numeric 2.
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

partial def encode (params : List Name) (e : Expr) : Array Json :=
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

def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def record (mod : Name) (ci : ConstantInfo) (bodies : Bool) : Json :=
  let body := if bodies then ci.value? true else none
  Json.mkObj [("module", toJson mod.toString), ("name", toJson ci.name.toString),
    ("path", Json.arr (parts ci.name)), ("kind", toJson (kind ci)),
    ("universes", toJson (ci.levelParams.map toString)),
    ("statement", Json.arr (encode ci.levelParams ci.type)),
    ("body", toJson (body.map (encode ci.levelParams))),
    ("bodyStatus", toJson (if !bodies then "omitted" else if body.isSome then "present" else "unavailable"))]

-- The Go boundary validates the entire graph, including arities, before
-- any candidate reaches this private worker.
def readName (j : Json) : Except String Name := do
  let mut n := Name.anonymous
  for c in ← j.getObjValAs? (Array Json) "name" do
    let s ← c.getObjValAs? String "text"
    if (c.getObjValAs? Bool "numeric").toOption.getD false then
      let some i := s.toNat? | throw "invalid numeric component"
      n := n.num i
    else
      n := n.str s
  return n

partial def readLevel (params : Array Name) (j : Json) : Except String Level := do
  let a := (j.getObjValAs? (Array Json) "args").toOption.getD #[]
  match ← j.getObjValAs? String "kind" with
  | "zero" => return .zero
  | "param" => return .param params[(j.getObjValAs? Nat "index").toOption.getD 0]!
  | "succ" => return .succ (← readLevel params a[0]!)
  | "max" => return .max (← readLevel params a[0]!) (← readLevel params a[1]!)
  | "imax" => return .imax (← readLevel params a[0]!) (← readLevel params a[1]!)
  | _ => throw "invalid level"

def readExpr (params : Array Name) (rows : Array Json) : Except String Expr := do
  let mut nodes : Array Expr := #[]
  for j in rows do
    let a := (j.getObjValAs? (Array Nat) "args").toOption.getD #[]
    let i := (j.getObjValAs? Nat "index").toOption.getD 0
    let s := (j.getObjValAs? String "literal").toOption.getD ""
    let n := Name.mkSimple ((j.getObjValAs? String "hint").toOption.getD "_")
    let bi : BinderInfo := match (j.getObjValAs? String "binder").toOption with
      | some "implicit" => .implicit
      | some "strictImplicit" => .strictImplicit
      | some "instImplicit" => .instImplicit
      | _ => .default
    let ls ← ((j.getObjValAs? (Array Json) "levels").toOption.getD #[]).mapM (readLevel params)
    let e : Expr ← match ← j.getObjValAs? String "kind" with
      | "bvar" => pure (.bvar i)
      | "sort" => pure (.sort ls[0]!)
      | "const" => do pure (.const (← readName j) ls.toList)
      | "app" => pure (.app nodes[a[0]!]! nodes[a[1]!]!)
      | "lambda" => pure (.lam n nodes[a[0]!]! nodes[a[1]!]! bi)
      | "forall" => pure (.forallE n nodes[a[0]!]! nodes[a[1]!]! bi)
      | "let" => pure (.letE n nodes[a[0]!]! nodes[a[1]!]! nodes[a[2]!]!
          ((j.getObjValAs? Bool "nonDep").toOption.getD false))
      | "nat" => do
        let some v := s.toNat? | throw "bad natural"
        pure (mkRawNatLit v)
      | "string" => pure (mkStrLit s)
      | "proj" => do pure (.proj (← readName j) i nodes[a[0]!]!)
      | _ => throw "invalid node"
    nodes := nodes.push e
  return nodes.back!

def checkProof (env : Environment) (decl : Declaration) : Bool := by
  first
  | exact (env.toKernelEnv.addDeclCore 0 4096 decl none).isOk
  | exact (env.toKernelEnv.addDeclCore 0 decl none).isOk

def check (env : Environment) (j : Json) : MetaM Json := do
  let count ← IO.ofExcept (j.getObjValAs? Nat "parameters")
  let params := ((List.range count).map fun i => Name.mkSimple s!"u{i}").toArray
  let t ← IO.ofExcept (readExpr params (← IO.ofExcept (j.getObjValAs? (Array Json) "statement")))
  let p ← IO.ofExcept (j.getObjValAs? (Array Json) "proof")
  let result (status : String) (axioms : Array String := #[]) :=
    Json.mkObj [("status", toJson status), ("axioms", toJson axioms)]
  let .ok ty := Kernel.check env {} t | return result "ill_typed"
  unless (Kernel.isDefEq env {} ty (mkSort .zero)).toOption == some true do
    return result "not_proposition"
  let mut deps := t.getUsedConstants
  if !p.isEmpty then
    let proof ← IO.ofExcept (readExpr params p)
    let mut n := Name.mkSimple "_golean_candidate"
    while env.contains n do n := .num n 0
    unless checkProof env (.thmDecl { name := n, levelParams := params.toList, type := t, value := proof }) do
      return result "invalid_proof"
    deps := deps ++ proof.getUsedConstants
  let mut axioms : NameSet := {}
  for dep in deps do
    for ax in ← GoLean.axioms dep do axioms := axioms.insert ax
  let names := (axioms.toArray.map toString).qsort (· < ·)
  if axioms.contains `sorryAx then return result "sorry" names
  return result (if p.isEmpty then "proposition" else "proved") names

def serve (env : Environment) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let ctx : Core.Context := { fileName := "<candidate>", fileMap := default, maxHeartbeats := 0 }
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let req ← IO.ofExcept (Json.parse line)
    let nonce ← IO.ofExcept (req.getObjValAs? String "nonce")
    let mut rows := #[]
    for candidate in ← IO.ofExcept (req.getObjValAs? (Array Json) "candidates") do
      let (r, _) ← ((check env candidate).run' {}).toIO ctx {env}
      rows := rows.push r
    stdout.putStrLn (nonce ++ " " ++ (Json.arr rows).compress)
    stdout.flush

def run (env : Environment) (req : Json) (mods : Array Name) (out : IO.FS.Handle) : IO Nat := do
  let mut count := 0
  let bodies ← IO.ofExcept (req.getObjValAs? Bool "bodies")
  let internal ← IO.ofExcept (req.getObjValAs? Bool "internal")
  for m in mods do
    let some i := env.header.moduleNames.idxOf? m | throw <| .userError s!"missing module {m}"
    let decls := env.header.moduleData[i]!.constants.filter fun ci => internal || !ci.name.isInternalDetail
    for ci in decls.qsort (fun a b => a.name.toString < b.name.toString) do
      out.putStrLn (record m ci bodies).compress
      count := count + 1
  return count

end Corpus

unsafe def main (args : List String) : IO Unit := do
  let [path] := args | throw <| .userError "missing output"
  initSearchPath (← findSysroot)
  let req ← IO.ofExcept (Json.parse (← (← IO.getStdin).getLine))
  let mods ← (← IO.ofExcept (req.getObjValAs? (Array String) "modules")).mapM fun s => do
    let some n := Syntax.decodeNameLit ("\x60" ++ s) | throw <| .userError s!"invalid module {s}"
    pure n
  let env ← importModules (mods.map fun m => {module := m}) {} (loadExts := false)
  if path == "--serve" then return ← Corpus.serve (env.setExporting false)
  let count ← IO.FS.withFile path .write fun out => Corpus.run (env.setExporting false) req mods out
  IO.println count
