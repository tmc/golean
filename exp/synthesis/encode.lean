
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
