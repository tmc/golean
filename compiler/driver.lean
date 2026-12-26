/-
Shared compiler queries. Append inspect.lean for ordinary inspection or
translate.lean for lean2go's isolated Lean 4.29.1 import. Run inspection as

    lake env lean --run driver.lean ROOT

in the Lake package being translated, after lake build, with a fresh
random nonce as the first line of standard input. It imports ROOT and
prints one line, `lean2go NONCE JSON`, describing:

- modules: the modules ROOT imports, outside Lean's own (Init, Std,
  Lean, Lake);
- exports: every declaration in those modules with an `@[export]`
  attribute: its Lean-level signature, as far as the compiled
  declaration has parameters, and its doc string;
- types: the inductive types of those modules that the signatures
  mention, directly or through the fields of another, with each
  constructor's field layout as the compiler stores it;
- decls: the compiler IR (Lean.IR.Decl) of every declaration the
  exports reach, including Lean's own library code, and the names
  that have no IR;
- theorems: the theorems of those modules that have a source range,
  each with the exports its statement is about: those its type
  mentions, directly or through a definition of those modules;
- policy: the declarations of those modules whose compiled code is
  not the definition the kernel checked, or that the kernel cannot
  see into: opaque and partial definitions, unsafe ones, and ones with
  implemented_by, extern or csimp;
- constructorIndices: verified compiler-generated constructor index helpers;
- axioms: for each export, the axioms its definition depends on.

The IR is the form Lean's C emitter consumes in this release, after
boxing, reference counting and reset/reuse expansion. The layout and
signature queries follow inlean's driver (github.com/shergin/inlean,
Apache-2.0). This file uses compiler internals that change between
Lean releases. The compatibility experiment admits only the selected
compiler revisions and reports layouts it cannot describe.

The nonce is read before ROOT is imported.
-/
import Lean

open Lean Meta

namespace Lean2Go

def coreModule (m : Name) : Bool :=
  match m.getRoot with
  | `Init | `Std | `Lean | `Lake => true
  | _ => false

def tag (t : String) (xs : Array Json) : Json :=
  Json.arr (#[Json.str t] ++ xs)

def num (n : Nat) : Json := toJson n

def tyJson : IR.IRType → Json
  | .float => "float"
  | .float32 => "float32"
  | .uint8 => "u8"
  | .uint16 => "u16"
  | .uint32 => "u32"
  | .uint64 => "u64"
  | .usize => "usize"
  | .erased => "erased"
  | .object => "object"
  | .tobject => "tobject"
  | .tagged => "tagged"
  | .void => "void"
  | .struct .. => "struct"
  | .union .. => "union"

def argJson : IR.Arg → Json
  | .var x => num x.idx
  | .erased => Json.null

def argsJson (ys : Array IR.Arg) : Json :=
  Json.arr (ys.map argJson)

def ctorJson (i : IR.CtorInfo) : Json :=
  Json.mkObj [("name", Json.str i.name.toString), ("cidx", num i.cidx),
    ("size", num i.size), ("usize", num i.usize), ("ssize", num i.ssize)]

def paramsJson (xs : Array IR.Param) : Json :=
  Json.arr <| xs.map fun p => Json.mkObj [("x", num p.x.idx), ("ty", tyJson p.ty)]

def exprJson : IR.Expr → Json
  | .ctor i ys => tag "ctor" #[ctorJson i, argsJson ys]
  | .reset n x => tag "reset" #[num n, num x.idx]
  | .reuse x i u ys => tag "reuse" #[num x.idx, ctorJson i, Json.bool u, argsJson ys]
  | .proj i x => tag "proj" #[num i, num x.idx]
  | .uproj i x => tag "uproj" #[num i, num x.idx]
  | .sproj n o x => tag "sproj" #[num n, num o, num x.idx]
  | .fap c ys => tag "fap" #[Json.str c.toString, argsJson ys]
  | .pap c ys => tag "pap" #[Json.str c.toString, argsJson ys]
  | .ap x ys => tag "ap" #[num x.idx, argsJson ys]
  | .box ty x => tag "box" #[tyJson ty, num x.idx]
  | .unbox x => tag "unbox" #[num x.idx]
  -- A Nat literal can exceed any JSON number.
  | .lit (.num v) => tag "num" #[Json.str (toString v)]
  | .lit (.str v) => tag "str" #[Json.str v]
  | .isShared x => tag "isShared" #[num x.idx]

/-- A function body as a flat array of statements ending in one terminator. -/
partial def bodyJson (b : IR.FnBody) (acc : Array Json := #[]) : Array Json :=
  match b with
  | .vdecl x ty e k => bodyJson k (acc.push (tag "let" #[num x.idx, tyJson ty, exprJson e]))
  | .jdecl j xs v k =>
    bodyJson k (acc.push (tag "jp" #[num j.idx, paramsJson xs, Json.arr (bodyJson v)]))
  | .set x i y k => bodyJson k (acc.push (tag "set" #[num x.idx, num i, argJson y]))
  | .setTag x c k => bodyJson k (acc.push (tag "setTag" #[num x.idx, num c]))
  | .uset x i y k => bodyJson k (acc.push (tag "uset" #[num x.idx, num i, num y.idx]))
  | .sset x i o y ty k =>
    bodyJson k (acc.push (tag "sset" #[num x.idx, num i, num o, num y.idx, tyJson ty]))
  -- Reference counts mean nothing to a garbage-collected target.
  | .inc _ _ _ _ k | .dec _ _ _ _ k | .del _ k => bodyJson k acc
  | .case tid x xty alts =>
    let alts := alts.map fun
      | .ctor i b => Json.mkObj [("cidx", num i.cidx), ("body", Json.arr (bodyJson b))]
      | .default b => Json.mkObj [("body", Json.arr (bodyJson b))]
    acc.push (tag "case" #[Json.str tid.toString, num x.idx, tyJson xty, Json.arr alts])
  | .ret a => acc.push (tag "ret" #[argJson a])
  | .jmp j ys => acc.push (tag "jmp" #[num j.idx, argsJson ys])
  | .unreachable => acc.push (tag "unreachable" #[])

partial def bodyRefs (b : IR.FnBody) (acc : Array Name) : Array Name :=
  match b with
  | .vdecl _ _ e k =>
    let acc := match e with
      | .fap c _ | .pap c _ => acc.push c
      | _ => acc
    bodyRefs k acc
  | .jdecl _ _ v k => bodyRefs k (bodyRefs v acc)
  | .case _ _ _ alts => alts.foldl (fun acc a => bodyRefs a.body acc) acc
  | .ret _ | .jmp _ _ | .unreachable => acc
  | other => bodyRefs other.body acc

def declJson (d : IR.Decl) : Json :=
  let base : List (String × Json) := [
    ("name", Json.str d.name.toString),
    ("sym", Json.str d.name.mangle),
    ("params", paramsJson d.params),
    ("type", tyJson d.resultType)]
  match d with
  | .fdecl _ _ _ body _ => Json.mkObj (base ++ [("body", Json.arr (bodyJson body))])
  | .extern .. => Json.mkObj (base ++ [("extern", Json.bool true)])

/-- IR of everything reachable from roots, in a fixed order, and the
names that have none. -/
def closure (env : Environment) (roots : Array Name) : Array IR.Decl × Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots.reverse
  let mut decls : Array IR.Decl := #[]
  let mut missing : Array Name := #[]
  while !todo.isEmpty do
    let name := todo.back!
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    match IR.findEnvDecl env name with
    | none => missing := missing.push name
    | some d =>
      decls := decls.push d
      if let .fdecl _ _ _ body _ := d then
        todo := todo ++ (bodyRefs body #[]).reverse
  return (decls, missing)

/-- A Lean type, as far as lean2go needs it to choose a Go type. -/
partial def typeJson (ty : Expr) : MetaM Json := do
  let ty ← whnfR ty
  if ← isProp ty then
    return Json.mkObj [("kind", "proof")]
  match ty.getAppFn with
  | .const n _ =>
    let args ← ty.getAppArgs.mapM fun a => do
      if ← isType a then typeJson a
      else
        match ← whnf a with
        | .lit (.natVal n) => pure (Json.mkObj [("kind", "nat"), ("value", Json.str (toString n))])
        | _ => pure (Json.mkObj [("kind", "term")])
    return Json.mkObj [("kind", "const"), ("name", Json.str n.toString), ("args", Json.arr args)]
  | .sort .. => return Json.mkObj [("kind", "sort")]
  | .forallE .. => return Json.mkObj [("kind", "fun")]
  | .fvar .. => return Json.mkObj [("kind", "param")]
  | _ => return Json.mkObj [("kind", "other")]

/-- Runs k on the parameters of d and its result type, as its Lean
type states them, as many parameters as the compiled declaration has. -/
def withSignature (d : IR.Decl) (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let info ← getConstInfo d.name
  if d.params.isEmpty then k #[] info.type
  else forallBoundedTelescope info.type (some d.params.size) (whnfType := true) k

def exportJson (d : IR.Decl) (exportName : Name) : MetaM Json := do
  withSignature d fun xs ret => do
    let ps ← xs.mapM fun x => do
      let ld ← x.fvarId!.getDecl
      return Json.mkObj [
        ("name", Json.str ld.userName.eraseMacroScopes.toString),
        ("type", ← typeJson ld.type),
        ("pp", Json.str (toString (← ppExpr ld.type)))]
    let env ← getEnv
    let doc := (← findDocString? env d.name).getD ""
    let module := match env.getModuleIdxFor? d.name with
      | some i => env.header.moduleNames[i.toNat]!.toString
      | none => ""
    return Json.mkObj [
      ("decl", Json.str d.name.toString),
      ("export", Json.str exportName.toString),
      ("module", Json.str module),
      ("params", Json.arr ps),
      ("ret", ← typeJson ret),
      ("retPp", Json.str (toString (← ppExpr ret))),
      ("doc", Json.str doc)]

def localName (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => !coreModule env.header.moduleNames[i.toNat]!
  | none => false

/-- The inductive types of the package that occur in ty, added to acc,
with the types their constructors' fields use. -/
partial def collectTypes (ty : Expr) (acc : Array Name) : MetaM (Array Name) := do
  let ty ← whnfR ty
  if ← isProp ty then return acc
  let mut acc := acc
  if let .const n _ := ty.getAppFn then
    let env ← getEnv
    if localName env n && !acc.contains n then
      if let some (.inductInfo iv) := env.find? n then
        acc := acc.push n
        for c in iv.ctors do
          let ci ← getConstInfo c
          acc ← forallTelescope ci.type fun xs _ =>
            (xs.extract iv.numParams xs.size).foldlM
              (fun acc x => do collectTypes (← inferType x) acc) acc
  for a in ty.getAppArgs do
    if ← isType a then acc ← collectTypes a acc
  return acc

def layoutJson (info : Compiler.LCNF.CtorFieldInfo) : MetaM Json := do
  if let .erased := info then return tag "erased" #[]
  if let .void := info then return tag "void" #[]
  if let .object i _ := info then return tag "object" #[num i]
  if let .usize i := info then return tag "usize" #[num i]
  if let .scalar sz offset ty := info then
    return tag "scalar" #[num sz, num offset, tyJson (IR.toIRType ty)]
  throwError "lean2go: unsupported constructor field layout"

/-- An inductive type: its constructors and where each field is stored. -/
def typeDefJson (n : Name) : MetaM Json := do
  let .inductInfo iv ← getConstInfo n | throwError "not an inductive type: {n}"
  let ir ←
    try
      pure <| IR.toIRType (← Compiler.LCNF.nameToImpureType n)
    catch _ =>
      throwError "type {n} has no compiled representation"
  let trivial ←
    try
      Compiler.LCNF.hasTrivialImpureStructure? n
    catch _ =>
      throwError "cannot determine trivial structure layout for {n}"
  let ctors ← iv.ctors.toArray.mapM fun c => do
    let layout ←
      try
        Compiler.LCNF.getCtorLayout c
      catch _ =>
        throwError "type {n} constructor {c} has no compiled layout (uncompiled or Prop inductive)"
    let ci ← getConstInfo c
    forallTelescope ci.type fun all _ => do
      let xs := all.extract iv.numParams all.size
      unless xs.size == layout.fieldInfo.size do
        throwError "type {n} constructor {c} has inconsistent field layout"
      let fields ← (xs.zip layout.fieldInfo).mapM fun (x, info) => do
        let ld ← x.fvarId!.getDecl
        return Json.mkObj [
          ("name", Json.str ld.userName.toString),
          ("type", ← typeJson ld.type),
          ("pp", Json.str (toString (← ppExpr ld.type))),
          ("layout", ← layoutJson info)]
      return Json.mkObj [
        ("name", Json.str c.toString),
        ("ctor", let i := layout.ctorInfo
          Json.mkObj [("name", Json.str i.name.toString), ("cidx", num i.cidx),
            ("size", num i.size), ("usize", num i.usize), ("ssize", num i.ssize)]),
        ("arity", num xs.size),
        ("fields", Json.arr fields)]
  return Json.mkObj [
    ("name", Json.str n.toString),
    ("ir", tyJson ir),
    ("structure", Json.bool (isStructure (← getEnv) n)),
    ("params", num iv.numParams),
    ("indices", num iv.numIndices),
    ("recursive", Json.bool iv.isRec),
    ("trivial", match trivial with | some t => num t.fieldIdx | none => Json.null),
    ("doc", Json.str ((← findDocString? (← getEnv) n).getD "")),
    ("ctors", Json.arr ctors)]

def signatureTypes (d : IR.Decl) (acc : Array Name) : MetaM (Array Name) := do
  withSignature d fun xs ret => do
    let acc ← xs.foldlM (fun acc x => do collectTypes (← inferType x) acc) acc
    collectTypes ret acc

/-- The constants e mentions, and, through the definitions of the
package that it reaches, the constants those mention, added to acc. -/
partial def reach (env : Environment) (e : Expr) (acc : NameSet) : NameSet :=
  e.getUsedConstants.foldl (init := acc) fun acc n =>
    if acc.contains n then acc
    else
      let acc := acc.insert n
      if !localName env n then acc
      else match env.find? n with
        | some (.defnInfo v) => reach env v.value acc
        | _ => acc

/-- Why the compiled code of declaration n, of the package, may not be
the definition the kernel checked, or none. -/
def policyReason (env : Environment) (n : Name) (ci : ConstantInfo) : Option String :=
  let mentions (c : Name) := ci.type.getUsedConstants.contains c ||
    (ci.value?.map (·.getUsedConstants.contains c) |>.getD false)
  if n.components.any (·.toString.startsWith "_native") then some "uses native_decide or bv_decide"
  else if mentions ``sorryAx then some "uses sorry"
  else if Compiler.getImplementedBy? env n |>.isSome then some "has implemented_by"
  else if isExtern env n then some "is extern"
  else match ci with
    | .opaqueInfo _ => some "is opaque or partial"
    | .defnInfo v =>
      match v.safety with
      | .unsafe => some "is unsafe"
      | .partial => some "is partial"
      | .safe => none
    | .axiomInfo _ => some "is an axiom"
    | _ => if ci.isUnsafe then some "is unsafe" else none

-- Lean 4.37 implements the constructor index of a multi-constructor
-- inductive with an unsafe call to getObjTagNat. Check the registered
-- pair and the implementation body before treating it as compiler output.
def ctorIndexAux (env : Environment) (n : Name) : Bool := Id.run do
  let idx := match n with | .str p "_impl" => p | _ => n
  let some ind := isCtorIdxCore? env idx | return false
  if ind.numCtors < 2 then return false
  let impl := idx.str "_impl"
  if isExtern env idx || isExtern env impl then return false
  unless env.getModuleIdxFor? idx == env.getModuleIdxFor? ind.name &&
      env.getModuleIdxFor? impl == env.getModuleIdxFor? ind.name do return false
  unless Compiler.getImplementedBy? env idx == some impl do return false
  let some (.defnInfo v) := env.find? impl | return false
  let mut body := v.value
  while body.isLambda do body := body.bindingBody!
  return body.isAppOfArity `getObjTagNat 2 && body.appArg! == .bvar 0

/-- The axioms of the constants among consts that csimp accepts: those
that state `@f = @g` for constants f and g. The compiler replaces f by g
in code compiled after such a theorem is tagged, but no definition that
it does so for depends on the theorem, so nothing else would show an
axiom the theorem rests on. This does not read the csimp extension,
which has no entry for a theorem tagged `local csimp`. The compiled code
does not say which theorems were applied, so every export is taken to
depend on all of them. -/
def replacementAxioms (consts : Array (Name × ConstantInfo)) : MetaM (Array Name) := do
  let mut axioms := #[]
  for (n, ci) in consts do
    if let some (_, .const .., .const ..) := ci.type.eq? then
      axioms := axioms ++ (← collectAxioms n)
  return axioms

def describe (env : Environment) (root : Name) (nativeCheck : Option (ConstantInfo → Bool)) : MetaM Json := do
  let translation := nativeCheck.isSome
  let reducesNative := nativeCheck.getD (fun _ => false)
  let modules := env.header.moduleNames.filter (!coreModule ·)
  -- Every constant of the package, sorted by name, so that the
  -- output does not depend on hash map order.
  let mut consts : Array (Name × ConstantInfo) := #[]
  for (n, ci) in env.constants.map₁ do
    if localName env n then consts := consts.push (n, ci)
  consts := consts.qsort (fun a b => Name.lt a.1 b.1)
  let mut policy := #[]
  let mut constructorIndices := #[]
  for (n, ci) in consts do
    -- Lean compiles every recursive definition from an auxiliary
    -- `_unsafe_rec` copy of its equations. That copy is compiler
    -- output, trusted as the rest is; a partial or unsafe source
    -- definition is reported under its own name.
    if n.components.getLast? == some `_unsafe_rec then continue
    if !translation && ctorIndexAux env n then
      if (isCtorIdxCore? env n).isSome then
        constructorIndices := constructorIndices.push n.toString
      continue
    let reason := if reducesNative ci then some "uses Lean.reduceBool or Lean.reduceNat"
                  else policyReason env n ci
    if let some why := reason then
      policy := policy.push <| Json.mkObj [("decl", Json.str n.toString), ("reason", Json.str why)]
  if translation && consts.any (reducesNative ·.2) then
    return Json.mkObj <| [("root", Json.str root.toString), ("policy", Json.arr policy)] ++
      ["modules", "exports", "types", "decls", "missing", "theorems", "axioms"].map (·, Json.arr #[])
  let mut exports : Array (IR.Decl × Name) := #[]
  let mut noCode : Array Name := #[]
  for (n, _) in consts do
    if let some e := getExportNameFor? env n then
      match IR.findEnvDecl env n with
      | some d => exports := exports.push (d, e)
      | none => noCode := noCode.push n
  let exportJsons ← exports.mapM fun (d, e) => exportJson d e
  let mut typeNames := #[]
  for (d, _) in exports do
    typeNames ← signatureTypes d typeNames
  let types ← typeNames.mapM typeDefJson
  let (decls, missing) := closure env (exports.map (·.1.name))
  let mut theorems := #[]
  for (n, ci) in consts do
    let .thmInfo v := ci | continue
    if n.isInternalDetail then continue
    if (← findDeclarationRanges? n).isNone then continue
    let r := reach env v.type {}
    let about := exports.filter (fun (d, _) => r.contains d.name) |>.map (·.1.name.toString)
    let module := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!.toString
      | none => ""
    theorems := theorems.push <| Json.mkObj [
      ("name", Json.str n.toString), ("module", Json.str module),
      ("about", toJson about)]
  -- Translation accounts for all possible rewrites, including local
  -- ones. Inspection reports the registered rules individually.
  if !translation then
    for idx in [:env.header.moduleNames.size] do
      let m := env.header.moduleNames[idx]!
      if coreModule m then continue
      let entries := Compiler.CSimp.ext.ext.getModuleEntries env idx
      for entry in entries do
        let e := match entry with | .global e | .scoped _ e => e
        policy := policy.push <| Json.mkObj [
          ("decl", Json.str e.thmName.toString),
          ("reason", Json.str s!"has csimp ({e.fromDeclName} -> {e.toDeclName})")]
  let replacing ← if translation then replacementAxioms consts else pure #[]
  let mut axioms := #[]
  for (d, _) in exports do
    let as := (NameSet.ofArray ((← collectAxioms d.name) ++ replacing)).toArray
    axioms := axioms.push <| Json.mkObj [
      ("decl", Json.str d.name.toString),
      ("axioms", toJson (as.map toString |>.qsort (· < ·)))]
  let fields := [
    ("root", Json.str root.toString),
    ("modules", toJson (modules.map toString)),
    ("exports", Json.arr exportJsons),
    ("types", Json.arr types),
    ("decls", Json.arr (decls.map declJson)),
    ("missing", toJson ((noCode ++ missing).map toString)),
    ("theorems", Json.arr theorems),
    ("policy", Json.arr policy),
    ("axioms", Json.arr axioms)]
  return Json.mkObj (if translation then fields else ("constructorIndices", toJson constructorIndices) :: fields)

def parseName (s : String) : IO Name := do
  let some n := Syntax.decodeNameLit ("`" ++ s) | throw <| .userError s!"invalid Lean name {s}"
  pure n
