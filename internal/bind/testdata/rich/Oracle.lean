import Rich

-- Print numeric JSON tuples from the Lean interpreter, independently of
-- the native shared library and the Go wrappers.
def main : IO Unit := do
  for n in [:33] do
    let xs := (Array.range n).map fun i =>
      (0 : UInt64) - 1 - i.toUInt64 * 0x9e3779b97f4a7c15
    let ys := Rich.arrayBump xs
    IO.println s!"[{xs.toList}, {ys.toList}]"
