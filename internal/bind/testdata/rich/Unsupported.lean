namespace Unsupported

structure Wrap64 where
  x : UInt64

structure WrapString where
  s : String

structure PairWithProof where
  a : UInt64
  b : UInt64
  ok : a = a

structure Named where
  name : String
  id : UInt64

structure EmptyStruct where

structure WithUSize where
  len : USize
  id : UInt64

structure BoxedPair (α : Type) where
  fst : α
  snd : UInt64

inductive Color where
  | red
  | green
  | blue

inductive Choice where
  | left (v : UInt64)
  | right (v : UInt32)

inductive Chain where
  | nil
  | cons (head : UInt64) (tail : Chain)

@[export unsup_opt_string]
def optString (x : Option String) : Option String := x

@[export unsup_opt_u32]
def optU32 (x : Option UInt32) : Option UInt32 := x

@[export unsup_wrap64]
def wrap64Echo (w : Wrap64) : Wrap64 := w

@[export unsup_wrap_string]
def wrapStringEcho (w : WrapString) : WrapString := w

@[export unsup_pair_proof]
def pairWithProofEcho (p : PairWithProof) : PairWithProof := p

@[export unsup_named]
def namedEcho (n : Named) : Named := n

@[export unsup_empty]
def emptyEcho (e : EmptyStruct) : EmptyStruct := e

@[export unsup_usize]
def withUSizeEcho (u : WithUSize) : WithUSize := u

@[export unsup_param]
def paramEcho (b : BoxedPair UInt64) : BoxedPair UInt64 := b

@[export unsup_enum]
def enumEcho (c : Color) : Color := c

@[export unsup_two_ctor]
def choiceEcho (c : Choice) : Choice := c

@[export unsup_recursive]
def chainEcho (c : Chain) : Chain := c

@[export unsup_nullary]
def nullaryVal : UInt64 := 42

@[export unsup_array_u32]
def arrayU32 (xs : Array UInt32) : Array UInt32 := xs

@[export unsup_except_param]
def exceptParam (x : Except String UInt64) : Except String UInt64 := x

@[export unsup_except_error]
def exceptError (n : UInt64) : Except UInt64 UInt64 := .error n

end Unsupported
