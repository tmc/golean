
/-- Whether ci mentions Lean.reduceBool or Lean.reduceNat, or an axiom
about them. Meta.whnf reduces them by running the compiled code of their
argument, so describe must not reduce a type of a package that uses
them. -/
def reducesNative (ci : ConstantInfo) : Bool :=
  let used (e : Expr) := e.getUsedConstants.any
    [``Lean.reduceBool, ``Lean.reduceNat, ``Lean.ofReduceBool, ``Lean.ofReduceNat].contains
  used ci.type || (ci.value? (allowOpaque := true)).any used

/-- The extensions whose state loadExtensions builds from the entries of
every module. Each holds only names that types are printed and unfolded
with, and none evaluates a constant that an entry names.

The rest of what describe reads needs no state: the compiler's IR, type
layouts, export names, extern and implemented_by, structures, doc
strings and declaration ranges are looked up in the entries of the
module that declares the name, which importModules loads as data. The
toolchain's functions refer to those extensions by identifier, so one
that is missing is an error when this file is elaborated. -/
def dataExtensions : List Name := [
  `Lean.Meta.Match.Extension.extension, -- matchers, printed as match
  `Lean.classExtension,                 -- classes, for instance arguments
  `reducibilityExtra]

/-- Sets the state of each environment extension of env, which
importModules has not done. Doing it there, with loadExts, would run the
package's code: some extensions, such as those for parsers and notation,
evaluate the constants that a module's entries name, and init attributes
run initializers. This gives every extension the entries of the
toolchain's modules, and only dataExtensions those of others. It is an
error if one of dataExtensions does not exist. -/
def loadExtensions (env : Environment) : IO Environment := do
  let exts ← persistentEnvExtensionsRef.get
  for n in dataExtensions do
    unless exts.any (·.name == n) do
      throw <| .userError s!"lean2go driver: Lean has no environment extension {n}"
  let core := env.header.moduleNames.map coreModule
  let mut env := env
  for ext in exts do
    let s := ext.toEnvExtension.getState (asyncMode := .sync) env
    let entries := if dataExtensions.contains ext.name then s.importedEntries else
      s.importedEntries.mapIdx fun i es => if core[i]! then es else #[]
    let state ← ext.addImportedFn entries { env, opts := {} }
    env := ext.toEnvExtension.setState (asyncMode := .sync) env { s with state }
  return env

/-- Imports root, finding modules in the toolchain and then in path. The
toolchain comes first, so that a module outside it named as one of its
own, such as Std.Extra, which coreModule would take for one, is not
found. -/
def load (path : String) (root : Name) : IO Environment := do
  let core ← getBuiltinSearchPath (← getBuildDir)
  searchPathRef.set (core ++ (System.SearchPath.parse path).filter (·.toString != ""))
  loadExtensions (← importModules #[{ module := root }] {} (loadExts := false))

end Lean2Go

open Lean2Go in
def main (args : List String) : IO UInt32 := do
  let nonce := (← (← IO.getStdin).getLine).trimAscii.toString
  if nonce.isEmpty then
    throw <| .userError "lean2go driver: no nonce on standard input"
  let [path, root] := args | throw <| .userError "usage: driver PATH ROOT"
  let root ← parseName root
  let env ← load path root
  let ctx : Core.Context := {
    fileName := "<lean2go>"
    fileMap := default
    maxHeartbeats := 0
  }
  let (json, _) ← ((describe env root (some reducesNative)).run' {} {}).toIO ctx { env }
  IO.println s!"lean2go {nonce} {json.compress}"
  return 0
