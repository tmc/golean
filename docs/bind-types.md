# Supported types in golean bind

`golean bind` generates typed Go wrappers from Lean compiler IR and type
definitions (`internal/bind`). Generated wrappers support primitive scalars,
arbitrary-precision `Nat` and `Int`, composable containers, nested structures,
monomorphic inductives, `Except` errors, and `IO` actions.

```lean
@[export checked_head]
def checkedHead (xs : Array UInt64) : Except String UInt64 :=
  match xs[0]? with
  | none => .error "empty array"
  | some x => .ok x
```

After opening the generated bindings (`Open`, `OpenVerified`, or
`OpenIsolated`), call the function as follows.

```go
x, err := b.CheckedHead([]uint64{42})
if err != nil {
    return err
}
fmt.Println(x) // 42
```

## Primitives and containers

| Lean type | Go type | Use | Notes |
| --- | --- | --- | --- |
| `UInt8`, `UInt16`, `UInt32`, `UInt64` | `uint8`, `uint16`, `uint32`, `uint64` | Parameter or result | Direct scalar IR (`u8`..`u64`) |
| `Int8`, `Int16`, `Int32`, `Int64` | `int8`, `int16`, `int32`, `int64` | Parameter or result | Two's-complement representation on `u8`..`u64` |
| `Bool` | `bool` | Parameter or result | Validated `<= 1` on unmarshal |
| `Float`, `Float32` | `float64`, `float32` | Parameter or result | IEEE-754 scalar IR (`float`, `float32`) |
| `String` | `string` | Parameter or result | Must be valid UTF-8; may contain NUL |
| `ByteArray` | `[]byte` | Parameter or result | Copied to/from Go slice |
| `Nat` | `*big.Int` | Parameter or result | Rejects nil and negative values |
| `Int` | `*big.Int` | Parameter or result | Rejects nil; handles arbitrary precision |
| `Option α` | `*T` | Parameter or result | Composable; `nil` represents `none` |
| `Array α` | `[]T` | Parameter or result | Composable (`Array UInt64`, `Array (Array UInt64)`, etc.) |
| `List α` | `[]T` | Parameter or result | Composable; iterative marshal/unmarshal with depth bounds |
| `Prod α β` | `Prod_<A>_<B>` (`{Fst, Snd}`) | Parameter or result | Composable product struct |
| `Sum α β` | `Sum_<A>_<B>` (`{IsRight, Inl, Inr}`) | Parameter or result | Composable tagged sum struct |
| `Except String α` | `(T, error)` | Result only | `.error msg` returns `errors.New(msg)` |
| `Except ε α` | `(T, error)` | Result only | Non-`String` error returns `*ExceptError[E]` (`errors.As`) |
| `IO α` (`IO Unit`) | `(T, error)` (`error`) | Result only | Compiler elides `IO.RealWorld` `void` param; maps `IO.Error` to `*lean.Error` |

Inputs and outputs are copied. A nil input slice represents an empty array
or list. A successful empty array result is a non-nil empty slice. Strings
must be valid UTF-8. Container element and payload types compose arbitrarily
up to bounded recursion depth.

## Structures and inductives

- **Nested structures**: Non-trivial `structure` types (`USize == 0`,
  `Trivial == nil`, no `erased`/`void` fields) with object fields, scalar
  fields, and nested structs generate Go structs using Lean's verified
  constructor object indices and scalar byte offsets.
- **Enums**: Pure nullary `inductive` types (`ir: "u8"` or `"u16"`) generate
  typed `uint8`/`uint16` constants and a `Valid()` method.
- **Monomorphic inductives**: Non-parameterized, non-indexed `inductive`
  types (including recursive types such as linked lists or ASTs) generate a Go
  interface and per-constructor Go structs.

## Explicit rejections

`golean bind` rejects higher-order function types (`fun`), parameterized or
indexed types (`Params > 0` or `Indices > 0`), `USize` fields, trivial
unboxed single-field wrappers (`Trivial != nil`), structures with `erased` or
`void` fields, empty `tagged` structures, `unsafe`/`partial`/`opaque`
declarations, `Except` in parameter position, and non-`IO` nullary exports.

The [rich fixture](../internal/bind/testdata/rich/Rich.lean),
[unsupported fixture](../internal/bind/testdata/rich/Unsupported.lean), and
[native example](../examples/native) exercise supported combinations,
signature verification, isolated execution, and explicit rejections:

```sh
GOWORK=off CGO_ENABLED=0 GOLEAN_TEST_RICH=1 go test -count=1 ./internal/bind
GOWORK=off CGO_ENABLED=0 go run ./examples/native
```
