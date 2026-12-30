namespace Consumer

def addOne (n : Nat) : Nat := n + 1

@[reducible] def redVal : Nat := 7
@[irreducible] def irredVal : Nat := 7

theorem add_zero_thm (n : Nat) : n + 0 = n := Nat.add_zero n

theorem comm_helper (a b : Nat) : a + b = b + a := Nat.add_comm a b

axiom customAx : True
theorem usesCustom : True := customAx
theorem usesSorry : False := by sorry

@[export consumer_add]
def exportAdd (a b : UInt64) : UInt64 := a + b

@[export consumer_make_mul]
def exportMakeMul (k : Nat) : IO (Nat → Nat) :=
  return fun x => k * x

@[export consumer_map_nat]
def exportMapNat (f : Nat → Nat) (xs : List Nat) : List Nat :=
  xs.map f

@[export consumer_run_io]
def exportRunIO (f : Nat → IO Nat) (x : Nat) : IO String := do
  try
    let v ← f x
    return s!"ok:{v}"
  catch e =>
    return s!"err:{e}"

end Consumer
