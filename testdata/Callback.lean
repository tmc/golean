namespace Callback

@[export cb_make_adder]
def makeAdder (base : Nat) : IO (Nat → Nat) :=
  return fun x => base + x

@[export cb_make_linear]
def makeLinear (a b : Nat) : IO (Nat → Nat) :=
  return fun x => a * x + b

@[export cb_make_join]
def makeJoin (_ : UInt8) : IO (String → String → String) :=
  return fun a b => a ++ ":" ++ b

def sum20Impl
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
     a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 : Nat) : Nat :=
  a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 +
  a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18 + a19 + a20

@[export cb_make_sum20]
def makeSum20 (_ : UInt8) :
    IO (Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
        Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) :=
  return sum20Impl

@[export cb_map_nat]
def mapNat (f : Nat → Nat) (xs : List Nat) : List Nat :=
  xs.map f

@[export cb_map_str]
def mapStr (f : String → String) (xs : List String) : List String :=
  xs.map f

@[export cb_call1]
def call1 (f : Nat → Nat) (a1 : Nat) : Nat :=
  f a1

@[export cb_call2]
def call2 (f : Nat → Nat → Nat) (a1 a2 : Nat) : Nat :=
  f a1 a2

@[export cb_call3]
def call3 (f : Nat → Nat → Nat → Nat) (a1 a2 a3 : Nat) : Nat :=
  f a1 a2 a3

@[export cb_call4]
def call4 (f : Nat → Nat → Nat → Nat → Nat) (a1 a2 a3 a4 : Nat) : Nat :=
  f a1 a2 a3 a4

@[export cb_call5]
def call5 (f : Nat → Nat → Nat → Nat → Nat → Nat) (a1 a2 a3 a4 a5 : Nat) : Nat :=
  f a1 a2 a3 a4 a5

@[export cb_call6]
def call6 (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (a1 a2 a3 a4 a5 a6 : Nat) : Nat :=
  f a1 a2 a3 a4 a5 a6

@[export cb_call7]
def call7 (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (a1 a2 a3 a4 a5 a6 a7 : Nat) : Nat :=
  f a1 a2 a3 a4 a5 a6 a7

@[export cb_call8]
def call8 (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat) (a1 a2 a3 a4 a5 a6 a7 a8 : Nat) : Nat :=
  f a1 a2 a3 a4 a5 a6 a7 a8

@[export cb_higher_order]
def higherOrder (mk : Nat → (Nat → Nat)) (a b : Nat) : Nat :=
  (mk a) b

@[export cb_run_io0]
def runIO0 (f : IO Nat) : IO Nat :=
  f

@[export cb_run_io1]
def runIO1 (f : Nat → IO Nat) (x : Nat) : IO Nat :=
  f x

@[export cb_catch_io]
def catchIO (f : Nat → IO Nat) (x : Nat) : IO String := do
  try
    let v ← f x
    return s!"ok:{v}"
  catch e =>
    return s!"err:{e}"

@[export cb_run_except]
def runExcept (f : Nat → Except String Nat) (x : Nat) : Except String Nat :=
  f x

@[export cb_spawn_tasks]
def spawnTasks (f : Nat → Nat) (n : Nat) : IO (Array Nat) := do
  let mut tasks : Array (Task Nat) := #[]
  for i in [0:n] do
    let t := Task.spawn (fun _ => f i)
    tasks := tasks.push t
  let mut out : Array Nat := #[]
  for t in tasks do
    out := out.push t.get
  return out

@[export cb_call_string_twice]
def callStringTwice (f : String → Nat) (s : String) : Nat :=
  f s + f s

end Callback
