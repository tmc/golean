import Lean
/-! Print the compiled IR reachable from the given modules, one JSON
declaration per line, keeping reference counts and borrowed parameters.
Modules are imported without running their initializers. -/
open Lean

def ty : IR.IRType → String
  | .float => "float" | .float32 => "float32" | .uint8 => "u8" | .uint16 => "u16"
  | .uint32 => "u32" | .uint64 => "u64" | .usize => "usize" | .erased => "erased"
  | .object => "obj" | .tobject => "tobj" | .tagged => "tagged" | .void => "void"
  | _ => "other"

def arg : IR.Arg → Json
  | .var x => toJson x.idx
  | .erased => toJson (-1 : Int)

def args (ys : Array IR.Arg) : Json := Json.arr (ys.map arg)
def params (xs : Array IR.Param) : Json :=
  Json.arr (xs.map fun p => Json.mkObj [("x", toJson p.x.idx), ("ty", ty p.ty), ("borrow", p.borrow)])

def stmt (op : String) (xs : List (String × Json)) : Json := Json.mkObj (("op", Json.str op) :: xs)

def expr : IR.Expr → List (String × Json)
  | .ctor i ys => [("e", "ctor"), ("fn", i.name.toString), ("args", args ys)]
  | .reset _ x => [("e", "reset"), ("args", args #[.var x])]
  | .reuse x _ _ ys => [("e", "reuse"), ("args", args (#[.var x] ++ ys))]
  | .proj i x => [("e", "proj"), ("i", toJson i), ("args", args #[.var x])]
  | .uproj _ x | .sproj _ _ x => [("e", "sproj"), ("args", args #[.var x])]
  | .fap c ys .. => [("e", "call"), ("fn", c.toString), ("args", args ys)]
  | .pap c ys .. => [("e", "pap"), ("fn", c.toString), ("args", args ys)]
  | .ap x ys => [("e", "ap"), ("args", args (#[.var x] ++ ys))]
  | .box t x => [("e", "box"), ("fn", ty t), ("args", args #[.var x])]
  | .unbox x => [("e", "unbox"), ("args", args #[.var x])]
  | .lit _ => [("e", "lit"), ("args", args #[])]
  | .isShared x => [("e", "isShared"), ("args", args #[.var x])]

partial def body (b : IR.FnBody) (acc : Array Json := #[]) : Array Json :=
  let v (x : IR.VarId) := toJson x.idx
  match b with
  | .vdecl x t e k => body k (acc.push (stmt "let" ([("x", v x), ("ty", Json.str (ty t))] ++ expr e)))
  | .jdecl j xs b k => body k (acc.push (stmt "jp" [("x", toJson j.idx), ("params", params xs), ("body", Json.arr (body b))]))
  | .set x _ y k => body k (acc.push (stmt "set" [("x", v x), ("args", args #[y])]))
  | .setTag x _ k => body k (acc.push (stmt "touch" [("x", v x)]))
  | .uset x _ _ k | .sset x _ _ _ _ k => body k (acc.push (stmt "touch" [("x", v x)]))
  | .inc x _ _ _ k => body k (acc.push (stmt "inc" [("x", v x)]))
  | .dec x _ _ _ k => body k (acc.push (stmt "dec" [("x", v x)]))
  | .del x k => body k (acc.push (stmt "touch" [("x", v x)]))
  | .case _ x _ alts => acc.push (stmt "case" [("x", v x), ("alts", Json.arr (alts.map fun a => Json.arr (body a.body)))])
  | .ret a => acc.push (stmt "ret" [("args", args #[a])])
  | .jmp j ys => acc.push (stmt "jmp" [("x", toJson j.idx), ("args", args ys)])
  | .unreachable => acc

partial def refs (b : IR.FnBody) (acc : Array Name) : Array Name :=
  match b with
  | .vdecl _ _ e k => refs k (match e with | .fap c .. | .pap c .. => acc.push c | _ => acc)
  | .jdecl _ _ v k => refs k (refs v acc)
  | .case _ _ _ alts => alts.foldl (fun acc a => refs a.body acc) acc
  | .ret _ | .jmp _ _ | .unreachable => acc
  | other => refs other.body acc

def binders : Expr → Array String
  | .forallE n _ b _ => #[n.eraseMacroScopes.toString] ++ binders b
  | _ => #[]

unsafe def main (argv : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := (argv.map String.toName).toArray
  let env ← importModules (mods.map fun m => {module := m}) {} (loadExts := false)
  let out ← IO.getStdout
  let mut todo : Array Name := #[]
  let mut own : NameSet := {}
  let mut lines : NameMap Nat := {}
  for m in mods do
    let some i := env.getModuleIdx? m | throw (IO.userError s!"module {m} not found")
    -- Files with a `module` header list private functions only in their IR.
    for d in IR.declMapExt.getModuleIREntries env i ++ IR.declMapExt.getModuleEntries env i do
      todo := todo.push d.name
      own := own.insert d.name
    for (n, r) in declRangeExt.getModuleEntries env i do
      lines := lines.insert n r.range.pos.line
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some d := IR.findEnvDecl env n
      | out.putStrLn (Json.mkObj [("name", n.toString), ("missing", true)]).compress; continue
    let mut o : List (String × Json) := [("name", n.toString), ("params", params d.params), ("own", own.contains n)]
    if let some l := lines.find? n then o := ("line", toJson l) :: o
    if let some c := env.find? n then o := ("names", toJson (binders c.type)) :: o
    if let .fdecl _ _ _ b _ := d then
      o := ("body", Json.arr (body b)) :: o
      todo := todo ++ refs b #[]
    out.putStrLn (Json.mkObj o).compress
  -- Lines of declarations that were inlined or specialized away.
  out.putStrLn (Json.mkObj [("lines", Json.mkObj (lines.toList.map fun (n, l) => (n.toString, toJson l)))]).compress
