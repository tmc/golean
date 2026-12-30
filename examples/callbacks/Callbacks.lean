namespace Callbacks

@[export callbacks_make_multiplier]
def makeMultiplier (factor : Nat) : IO (Nat → Nat) :=
  return fun x => factor * x

@[export callbacks_map_nats]
def mapNats (f : Nat → Nat) (xs : List Nat) : List Nat :=
  xs.map f

@[export callbacks_run_effect]
def runEffect (f : Nat → IO Nat) (x : Nat) : IO String := do
  try
    let v ← f x
    return s!"effect:{v}"
  catch e =>
    return s!"caught:{e}"

end Callbacks
