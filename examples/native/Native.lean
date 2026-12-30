namespace Native

inductive Priority where
  | low
  | normal
  | high

structure Header where
  version : UInt8
  tag     : String

structure Envelope where
  header   : Header
  seq      : UInt64
  weight   : Float
  urgent   : Bool
  priority : Priority

inductive Expr where
  | lit (val : Int)
  | add (lhs rhs : Expr)

@[export native_eval_expr]
def evalExpr : Expr → Int
  | .lit v => v
  | .add l r => evalExpr l + evalExpr r

@[export native_scale_nat]
def scaleNat (n : Nat) (factor : UInt64) : Nat := n * factor.toNat

@[export native_bump_envelope]
def bumpEnvelope (e : Envelope) : Envelope :=
  { e with
    seq := e.seq + 1
    urgent := !e.urgent
    priority := match e.priority with
      | .low => .normal
      | .normal => .high
      | .high => .high }

@[export native_summarize_io]
def summarizeIO (items : List (Prod String UInt64)) : IO String := do
  if items.isEmpty then
    throw (IO.userError "no items to summarize")
  let mut total : UInt64 := 0
  for (_, v) in items do
    total := total + v
  return s!"{items.length} items, total={total}"

@[export native_safe_lookup]
def safeLookup (xs : Array UInt64) (idx : Nat) : Except UInt64 UInt64 :=
  match xs[idx]? with
  | some v => .ok v
  | none => .error idx.toUInt64

@[export native_unsafe_lookup]
def unsafeLookup (xs : Array UInt64) (idx : Nat) : UInt64 := xs[idx]!

@[export native_spin]
def spin (steps : UInt64) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for i in [:steps.toNat] do
    acc := acc + i.toUInt64 + 1
  return acc

end Native
