import Lean
open Lean Elab

initialize
  if (← IO.getEnv "GOLEAN_TEST_FAIL_PROBE_INIT") == some "1" then
    throw (IO.userError "deliberate probe initialization failure")

@[export probe_add] def add (a b : UInt64) : UInt64 := a + b

@[export probe_mul_add] def mulAdd (a b c : UInt64) : UInt64 := a * b + c

@[export probe_four] def four (a b c d : UInt64) : UInt64 := a * b + c - d

@[export probe_five] def five (a b c d e : UInt64) : UInt64 := four a b c d * e

@[export probe_sum_squares] def sumSquares (n : UInt64) : UInt64 := Id.run do
  let mut acc : UInt64 := 0
  for i in [0:n.toNat] do
    acc := acc + i.toUInt64 * i.toUInt64
  return acc

@[export probe_greet] def greet (s : String) : String := s!"hello, {s} ({s.length} chars)"

-- @[export] functions take every object argument owned: Lean rejects
-- borrow annotations on them.
@[export probe_length] def strLength (s : String) : UInt64 := s.length.toUInt64

@[export probe_fact] def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

@[export probe_nat_repr] def natRepr (n : Nat) : String := toString n

@[export probe_get] def getAt (a : Array Nat) (i : Nat) : Nat := a[i]!

@[export probe_pair] def pair (a b : String) : String × String := (b, a)

@[export probe_io] def sayIO (n : UInt32) : IO UInt32 := return n + 1

@[export probe_throw] def throwIO (s : String) : IO UInt32 :=
  throw (IO.userError s!"lean error: {s}")

/-- Elaborate Lean source text and return its messages, one per line. -/
@[export probe_check] unsafe def check (src : String) : IO String := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let inputCtx := Parser.mkInputContext src "<go>"
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let (env, messages) ← processHeader header {} messages inputCtx
  let s ← IO.processCommands inputCtx parserState (Command.mkState env messages {})
  let mut out := ""
  for m in s.commandState.messages.toList do
    out := out ++ (← m.toString)
  return out
