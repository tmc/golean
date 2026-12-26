
end Lean2Go

open Lean2Go in
def main (args : List String) : IO UInt32 := do
  let nonce := (← (← IO.getStdin).getLine).trimAscii.toString
  if nonce.isEmpty then
    throw <| .userError "lean2go driver: no nonce on standard input"
  let [root] := args | throw <| .userError "usage: driver ROOT"
  let root ← parseName root
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := root }] {} (loadExts := false)
  let ctx : Core.Context := {
    fileName := "<lean2go>"
    fileMap := default
    maxHeartbeats := 0
  }
  let (json, _) ← ((describe env root none).run' {} {}).toIO ctx { env }
  IO.println s!"lean2go {nonce} {json.compress}"
  return 0
