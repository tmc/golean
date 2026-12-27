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

end Rich
