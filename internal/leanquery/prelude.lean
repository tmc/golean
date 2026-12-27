import Lean

open Lean in
/-- Visit the kernel dependencies of root, including opaque bodies and
constructors. An inductive and its constructors form a cycle. A visited
set breaks the cycle for this root without caching a partial answer
for a later root. -/
def GoLean.dependencies (root : Name) : MetaM (Array Name) := do
  let env := (← getEnv).setExporting false
  let mut seen : NameSet := {}
  let mut todo := [root]
  repeat
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "missing dependency {n} of {root}"
    for dep in ci.type.getUsedConstants do todo := dep :: todo
    if let some body := ci.value? true then
      for dep in body.getUsedConstants do todo := dep :: todo
    if let .inductInfo ind := ci then
      todo := ind.ctors ++ todo
  return seen.toArray

open Lean in
def GoLean.axioms (root : Name) : MetaM (Array Name) := do
  let env := (← getEnv).setExporting false
  return (← GoLean.dependencies root).filter fun n =>
    match env.find? n with
    | some (.axiomInfo _) => true
    | _ => false
