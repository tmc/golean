module

/-! Pairs of functions that differ only in one hidden cost. -/

structure Log where
  items : Array Nat
  count : Nat
  deriving Inhabited

/-- The size is read after the push, so the push copies. -/
@[noinline] def copyPush (a : Log) (x : Nat) : Log :=
  { items := a.items.push x, count := a.count + a.items.size }

@[noinline] def inPlacePush (a : Log) (x : Nat) : Log :=
  let ⟨items, count⟩ := a
  let n := items.size
  { items := items.push x, count := count + n }

partial def copyLoop (a : Log) (i n : Nat) : Log :=
  if i == n then a else copyLoop (copyPush a i) (i + 1) n

partial def inPlaceLoop (a : Log) (i n : Nat) : Log :=
  if i == n then a else inPlaceLoop (inPlacePush a i) (i + 1) n

@[noinline, export perf_get_owned] def getOwned (t : ByteArray) (i : UInt64) : UInt64 :=
  i + (t.get! i.toNat).toUInt64

@[noinline] def getBorrowed (t : @& ByteArray) (i : UInt64) : UInt64 :=
  i + (t.get! i.toNat).toUInt64

partial def ownedLoop (t : ByteArray) (acc i n : UInt64) : UInt64 :=
  if i == n then acc else ownedLoop t (acc + getOwned t i) (i + 1) n

partial def borrowedLoop (t : @& ByteArray) (acc i n : UInt64) : UInt64 :=
  if i == n then acc else borrowedLoop t (acc + getBorrowed t i) (i + 1) n

def tasks (t : ByteArray) (n : UInt64) : List UInt64 :=
  let owned := Task.spawn fun _ => ownedLoop t 0 0 n
  let borrowed := Task.spawn fun _ => borrowedLoop t 0 0 n
  [owned.get, borrowed.get]

partial def closureLoop (f : Nat → Nat) (acc i : Nat) : Nat :=
  if i == 0 then acc else closureLoop f (acc + f i) (i - 1)

@[specialize] partial def specializedLoop (f : Nat → Nat) (acc i : Nat) : Nat :=
  if i == 0 then acc else specializedLoop f (acc + f i) (i - 1)

def closures (k n : Nat) : Nat :=
  closureLoop (· + k) 0 n + specializedLoop (· * k) 0 n

partial def boxLoop (xs : Array UInt64) (i : UInt64) : Array UInt64 :=
  if i == 0 then xs else boxLoop (xs.push i) (i - 1)

partial def flatLoop (xs : ByteArray) (i : UInt64) : ByteArray :=
  if i == 0 then xs else flatLoop (xs.push i.toUInt8) (i - 1)

/-- Returns its state, unchanged or not, inside a result. -/
@[noinline] def checkItem (x : Nat) : StateT Log (EIO String) Unit := do
  if x == 0 then throw "zero"
  modify fun s => { s with count := s.count + x }

@[noinline] def addItem (x : Nat) : StateT Log (EIO String) Unit := do
  checkItem x
  modify fun s => { s with items := s.items.push x }

/-- The handler needs the state from before the attempt, so addItem copies. -/
def tryLoop (xs : Array Nat) : StateT Log (EIO String) Unit := do
  for x in xs do
    try addItem x catch _ => pure ()

def plainLoop (xs : Array Nat) : StateT Log (EIO String) Unit := do
  for x in xs do
    addItem x
