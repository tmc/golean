namespace Rich

structure Pair64 where
  a : UInt64
  b : UInt64

structure Packet where
  tag     : UInt8
  ok      : Bool
  seq     : UInt16
  id      : UInt32
  payload : UInt64

structure Flags where
  enabled : Bool
  level   : UInt8
  code    : UInt32

inductive Color where
  | red
  | green
  | blue

structure Inner where
  tag   : UInt8
  label : String

structure Outer where
  inner : Inner
  count : UInt64
  ok    : Bool
  ratio : Float
  color : Color

inductive Choice where
  | left (v : UInt64)
  | right (v : UInt32)
  | empty

inductive Chain where
  | nil
  | cons (head : UInt64) (tail : Chain)

@[export rich_ba_echo]
def baEcho (b : ByteArray) : ByteArray := b

@[export rich_ba_len]
def baLen (b : ByteArray) : UInt64 := b.size.toUInt64

@[export rich_ba_empty]
def baEmpty (_ : UInt64) : ByteArray := ByteArray.empty

@[export rich_ba_append]
def baAppend (a b : ByteArray) : ByteArray := a ++ b

@[export rich_ba_count_zeros]
def baCountZeros (b : ByteArray) : UInt64 := Id.run do
  let mut count : UInt64 := 0
  for i in [:b.size] do
    if b.get! i == 0 then
      count := count + 1
  return count

@[export rich_ba_xor]
def baXor (b : ByteArray) (mask : UInt8) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity b.size
  for i in [:b.size] do
    out := out.push (b.get! i ^^^ mask)
  return out

@[export rich_ba_tag]
def baTag (b : ByteArray) (tag : String) : ByteArray := tag.toUTF8 ++ b

@[export rich_opt_echo]
def optEcho (x : Option UInt64) : Option UInt64 := x

@[export rich_opt_none]
def optNone (_ : UInt64) : Option UInt64 := none

@[export rich_opt_some]
def optSome (x : UInt64) : Option UInt64 := some x

@[export rich_opt_inc]
def optInc (x : Option UInt64) : Option UInt64 :=
  match x with
  | none => none
  | some v => some (v + 1)

@[export rich_opt_unwrap_or]
def optUnwrapOr (x : Option UInt64) (fallback : UInt64) : UInt64 :=
  match x with
  | none => fallback
  | some v => v

@[export rich_opt_add]
def optAdd (a b : Option UInt64) : Option UInt64 :=
  match a, b with
  | some x, some y => some (x + y)
  | _, _ => none

@[export rich_opt_str]
def optStr (x : Option String) : Option String := x

@[export rich_opt_u32]
def optU32 (x : Option UInt32) : Option UInt32 := x

@[export rich_pair64_echo]
def pair64Echo (p : Pair64) : Pair64 := p

@[export rich_pair64_swap]
def pair64Swap (p : Pair64) : Pair64 := { a := p.b, b := p.a }

@[export rich_pair64_sum]
def pair64Sum (p : Pair64) : UInt64 := p.a + p.b

@[export rich_pair64_add]
def pair64Add (x y : Pair64) : Pair64 := { a := x.a + y.a, b := x.b + y.b }

@[export rich_packet_echo]
def packetEcho (p : Packet) : Packet := p

@[export rich_packet_mutate]
def packetMutate (p : Packet) : Packet :=
  { tag := p.tag + 1
    ok := !p.ok
    seq := p.seq + 2
    id := p.id + 3
    payload := p.payload + 4 }

@[export rich_packet_checksum]
def packetChecksum (p : Packet) : UInt64 :=
  p.payload + p.id.toUInt64 * 1000 + p.seq.toUInt64 * 100 + p.tag.toUInt64 * 10 + (if p.ok then 1 else 0)

@[export rich_flags_flip]
def flagsFlip (f : Flags) : Flags :=
  { enabled := !f.enabled
    level := f.level ^^^ 0xff
    code := f.code + 1 }

@[export rich_array_bump]
def arrayBump (xs : Array UInt64) : Array UInt64 := xs.map (· + 1)

@[export rich_array_rev]
def arrayRev (xs : Array String) : Array String := xs.reverse

@[export rich_array_u32]
def arrayU32 (xs : Array UInt32) : Array UInt32 := xs.map (· + 1)

@[export rich_array_bool]
def arrayBool (xs : Array Bool) : Array Bool := xs.map (!·)

@[export rich_array_nested]
def arrayNested (xs : Array (Array UInt64)) : Array (Array UInt64) := xs.reverse

@[export rich_checked_head]
def checkedHead (xs : Array UInt64) : Except String UInt64 :=
  match xs[0]? with
  | none => .error "empty λ 100%"
  | some n => .ok n

@[export rich_checked_rev]
def checkedRev (xs : Array String) : Except String (Array String) :=
  if xs.isEmpty then .error "" else .ok (arrayRev xs)

@[export rich_checked_name]
def checkedName (s : String) : Except String String :=
  if s.isEmpty then .error "missing" else .ok s

@[export rich_checked_bump]
def checkedBump (xs : Array UInt64) : Except String (Array UInt64) :=
  if xs.isEmpty then .error "empty" else .ok (arrayBump xs)

@[export rich_checked_bytes]
def checkedBytes (b : ByteArray) : Except String ByteArray :=
  if b.isEmpty then .error "empty" else .ok b

@[export rich_signed_sum]
def signedSum (a : Int8) (b : Int16) (c : Int32) (d : Int64) : Int64 :=
  a.toInt64 + b.toInt64 + c.toInt64 + d

@[export rich_float_add]
def floatAdd (a b : Float) : Float := a + b

@[export rich_float32_add]
def float32Add (a b : Float32) : Float32 := a + b

@[export rich_nat_add]
def natAdd (a b : Nat) : Nat := a + b

@[export rich_int_sub]
def intSub (a b : Int) : Int := a - b

@[export rich_list_rev]
def listRev (xs : List String) : List String := xs.reverse

@[export rich_list_prod]
def listProd (xs : List (Prod UInt64 Bool)) : List (Prod UInt64 Bool) :=
  xs.map fun (n, b) => (n + 1, !b)

@[export rich_sum_flip]
def sumFlip (s : Sum UInt64 String) : Sum String UInt64 :=
  match s with
  | .inl n => .inr n
  | .inr str => .inl str

@[export rich_except_code]
def exceptCode (n : UInt64) : Except UInt64 String :=
  if n == 0 then .error 404 else .ok s!"code:{n}"

@[export rich_io_greet]
def ioGreet (name : String) : IO String := do
  if name.isEmpty then
    throw (IO.userError "empty name")
  return s!"hello {name}"

@[export rich_io_inc]
def ioInc (n : UInt64) : IO UInt64 := return n + 1

@[export rich_io_const]
def ioConst : IO UInt64 := return 77

@[export rich_io_noop]
def ioNoop (ok : Bool) : IO Unit := do
  if !ok then
    throw (IO.userError "failed noop")

@[export rich_outer_echo]
def outerEcho (o : Outer) : Outer :=
  { o with
    inner := { o.inner with tag := o.inner.tag + 1 }
    count := o.count + 10
    ok := !o.ok }

@[export rich_color_next]
def colorNext (c : Color) : Color :=
  match c with
  | .red => .green
  | .green => .blue
  | .blue => .red

@[export rich_choice_echo]
def choiceEcho (c : Choice) : Choice := c

@[export rich_chain_sum]
def chainSum : Chain → UInt64
  | .nil => 0
  | .cons h t => h + chainSum t

@[export rich_chain_echo]
def chainEcho (c : Chain) : Chain := c

@[export rich_panic_get]
def panicGet (xs : Array UInt64) (i : Nat) : UInt64 := xs[i]!

@[export rich_spin]
def spin (n : UInt64) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for i in [:n.toNat] do
    acc := acc + i.toUInt64 + 1
  return acc

end Rich
