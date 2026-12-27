# Arrays and fallible results in golean bind

An exported Lean function can take an array and report errors directly.

```lean
@[export checked_head]
def checkedHead (xs : Array UInt64) : Except String UInt64 :=
  match xs[0]? with
  | none => .error "empty array"
  | some x => .ok x
```

After opening the generated bindings, call the function as follows.

```go
x, err := b.CheckedHead([]uint64{42})
if err != nil {
    return err
}
fmt.Println(x) // 42
```

| Lean type | Go type | Use |
| --- | --- | --- |
| `Array UInt64` | `[]uint64` | Parameter or result |
| `Array String` | `[]string` | Parameter or result |
| `Except String α` | `(T, error)` | Result only |

For `Except`, the success type must be `UInt64`, `String`, `ByteArray`,
`Array UInt64`, or `Array String`. The corresponding Go values are
`uint64`, `string`, `[]byte`, `[]uint64`, and `[]string`.
The generator rejects other element and payload types, nested arrays,
and incompatible IR representations.

An explicit `.error msg` returns the Go zero value and a non-nil error
whose text is exactly `msg`, even when empty. The same error channel
reports conversion failures. A Lean panic can still return a default
value without a Go error. Direct native calls cannot be interrupted.

Inputs and outputs are copied. A nil input slice represents an empty
array. A successful empty array result is a non-nil empty slice.
Strings must be valid UTF-8 and may contain NUL. Each `UInt64` element
in an `Array UInt64` is boxed separately. For raw bytes, use `ByteArray`.

The [fixture](../internal/bind/testdata/rich/Rich.lean) exercises all
supported combinations. With the matching native Lean 4.37.1 toolchain
installed, compare generated bindings with the interpreter and check
unsupported signatures using

```sh
GOWORK=off CGO_ENABLED=0 GOLEAN_TEST_RICH=1 go test -count=1 ./internal/bind
```
