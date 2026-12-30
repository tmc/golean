namespace Unsupported

structure Wrap64 where
  x : UInt64

structure WrapString where
  s : String

structure PairWithProof where
  a : UInt64
  b : UInt64
  ok : a = a

structure EmptyStruct where

structure WithUSize where
  len : USize
  id : UInt64

structure BoxedPair (α : Type) where
  fst : α
  snd : UInt64

inductive ParamBox (α : Type) where
  | mk (v : α)

inductive Vec : Nat → Type where
  | nil : Vec 0
  | cons (x : UInt64) (xs : Vec n) : Vec (n + 1)

@[export unsup_wrap64]
def wrap64Echo (w : Wrap64) : Wrap64 := w

@[export unsup_wrap_string]
def wrapStringEcho (w : WrapString) : WrapString := w

@[export unsup_pair_proof]
def pairWithProofEcho (p : PairWithProof) : PairWithProof := p

@[export unsup_empty]
def emptyEcho (e : EmptyStruct) : EmptyStruct := e

@[export unsup_usize]
def withUSizeEcho (u : WithUSize) : WithUSize := u

@[export unsup_param]
def paramEcho (b : BoxedPair UInt64) : BoxedPair UInt64 := b

@[export unsup_param_ind]
def paramIndEcho (b : ParamBox UInt64) : ParamBox UInt64 := b

@[export unsup_indexed]
def vecEcho (v : Vec 2) : Vec 2 := v

@[export unsup_fun]
def higherOrder (f : UInt64 → UInt64) (x : UInt64) : UInt64 := f x

@[export unsup_nullary]
def nullaryVal : UInt64 := 42

@[export unsup_except_param]
def exceptParam (x : Except String UInt64) : Except String UInt64 := x

@[export unsup_partial]
partial def partialLoop (x : UInt64) : UInt64 := partialLoop x

@[export unsup_opaque]
opaque opaqueVal (x : UInt64) : UInt64 := x

@[export unsup_unsafe]
unsafe def unsafeVal (x : UInt64) : UInt64 := x

end Unsupported
