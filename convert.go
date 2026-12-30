package lean

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"math/bits"
	"runtime"
	"strings"

	"github.com/tmc/golean/liblean"
)

const maxSmallNat = uint64(1<<63 - 1)

// ErrSignatureMismatch reports that a Lean shared library's symbols, ABI digest,
// or inspected signatures do not match the generated Go bindings.
var ErrSignatureMismatch = errors.New("lean: signature mismatch")

// ErrStaleLibrary reports that a Lean shared library is older than its project's
// sources or built .olean files.
var ErrStaleLibrary = errors.New("lean: stale shared library")

// IsolatedCallError reports that an isolated worker process aborted or exited
// abnormally while executing a generated Lean export.
type IsolatedCallError struct {
	Symbol   string
	ExitCode int
	Stderr   string
	Err      error
}

func (e *IsolatedCallError) Error() string {
	if s := strings.TrimSpace(e.Stderr); s != "" {
		return fmt.Sprintf("lean: isolated call %s failed (exit %d): %s", e.Symbol, e.ExitCode, s)
	}
	if e.Err != nil {
		return fmt.Sprintf("lean: isolated call %s failed (exit %d): %v", e.Symbol, e.ExitCode, e.Err)
	}
	return fmt.Sprintf("lean: isolated call %s failed (exit %d)", e.Symbol, e.ExitCode)
}

func (e *IsolatedCallError) Unwrap() error { return e.Err }

// NewNat returns a Lean Nat representing n, owned by the caller.
// It rejects nil and negative values.
func NewNat(n *big.Int) (Object, error) {
	if n == nil {
		return 0, errors.New("lean: nat: nil *big.Int")
	}
	if n.Sign() < 0 {
		return 0, errors.New("lean: nat: negative value")
	}
	if n.IsUint64() {
		v := n.Uint64()
		if v <= maxSmallNat {
			return Box(v), nil
		}
		o, err := liblean.BigUint64ToNat(v)
		if err != nil {
			return 0, fmt.Errorf("lean: nat: %w", err)
		}
		return o, nil
	}
	b := append([]byte(n.String()), 0)
	o, err := liblean.CstrToNat(&b[0])
	runtime.KeepAlive(b)
	if err != nil {
		return 0, fmt.Errorf("lean: nat: %w", err)
	}
	return o, nil
}

// Nat returns the value of the Lean Nat object o, which it borrows.
func Nat(o Object) (*big.Int, error) {
	if o == 0 {
		return nil, errors.New("lean: nat: null object")
	}
	if IsScalar(o) {
		return new(big.Int).SetUint64(Unbox(o)), nil
	}
	if tag := Tag(o); tag != TagMPZ {
		return nil, fmt.Errorf("lean: nat: unexpected object tag %d", tag)
	}
	nonneg, err := liblean.IntBigNonneg(o)
	if err != nil {
		return nil, fmt.Errorf("lean: nat: %w", err)
	}
	if !nonneg {
		return nil, errors.New("lean: nat: negative mpz object")
	}
	return mpzMag(o)
}

func mpzMag(o Object) (*big.Int, error) {
	cur := o
	owned := false
	defer func() {
		if owned {
			Dec(cur)
		}
	}()
	shift64 := Box(64)
	var words []big.Word
	for {
		if IsScalar(cur) {
			v := Unbox(cur)
			if v != 0 || len(words) == 0 {
				words = appendUint64Word(words, v)
			}
			break
		}
		if tag := Tag(cur); tag != TagMPZ {
			return nil, fmt.Errorf("lean: nat: unexpected object tag %d", tag)
		}
		lo, err := liblean.Uint64OfBigNat(cur)
		if err != nil {
			return nil, fmt.Errorf("lean: nat: %w", err)
		}
		words = appendUint64Word(words, lo)
		next, err := liblean.NatShiftr(cur, shift64)
		if err != nil {
			return nil, fmt.Errorf("lean: nat: %w", err)
		}
		if owned {
			Dec(cur)
		}
		cur = next
		owned = true
		if cur == Box(0) {
			break
		}
	}
	return new(big.Int).SetBits(words), nil
}

func appendUint64Word(words []big.Word, v uint64) []big.Word {
	if bits.UintSize == 64 {
		return append(words, big.Word(v))
	}
	return append(words, big.Word(uint32(v)), big.Word(uint32(v>>32)))
}

// NewInt returns a Lean Int representing n, owned by the caller.
func NewInt(n *big.Int) (Object, error) {
	if n == nil {
		return 0, errors.New("lean: int: nil *big.Int")
	}
	if n.IsInt64() {
		v := n.Int64()
		if v >= math.MinInt32 && v <= math.MaxInt32 {
			return Box(uint64(uint32(int32(v)))), nil
		}
		o, err := liblean.BigInt64ToInt(v)
		if err != nil {
			return 0, fmt.Errorf("lean: int: %w", err)
		}
		return o, nil
	}
	b := append([]byte(n.String()), 0)
	o, err := liblean.CstrToInt(&b[0])
	runtime.KeepAlive(b)
	if err != nil {
		return 0, fmt.Errorf("lean: int: %w", err)
	}
	return o, nil
}

// Int returns the value of the Lean Int object o, which it borrows.
func Int(o Object) (*big.Int, error) {
	if o == 0 {
		return nil, errors.New("lean: int: null object")
	}
	if IsScalar(o) {
		if Unbox(o) > math.MaxUint32 {
			return nil, fmt.Errorf("lean: int: scalar %#x out of 32-bit range", Unbox(o))
		}
		return big.NewInt(liblean.ScalarToInt64(o)), nil
	}
	if tag := Tag(o); tag != TagMPZ {
		return nil, fmt.Errorf("lean: int: unexpected object tag %d", tag)
	}
	nonneg, err := liblean.IntBigNonneg(o)
	if err != nil {
		return nil, fmt.Errorf("lean: int: %w", err)
	}
	absObj, err := liblean.NatAbs(o)
	if err != nil {
		return nil, fmt.Errorf("lean: int: %w", err)
	}
	defer Dec(absObj)
	mag, err := Nat(absObj)
	if err != nil {
		return nil, err
	}
	if !nonneg {
		mag.Neg(mag)
	}
	return mag, nil
}

// BoxInt8 returns v as a boxed scalar Lean Int8.
func BoxInt8(v int8) Object {
	return Box(uint64(uint8(v)))
}

// UnboxInt8 returns the value of a boxed scalar Lean Int8.
func UnboxInt8(o Object) int8 {
	return int8(uint8(Unbox(o)))
}

// BoxInt16 returns v as a boxed scalar Lean Int16.
func BoxInt16(v int16) Object {
	return Box(uint64(uint16(v)))
}

// UnboxInt16 returns the value of a boxed scalar Lean Int16.
func UnboxInt16(o Object) int16 {
	return int16(uint16(Unbox(o)))
}

// BoxInt32 returns v as a boxed scalar Lean Int32.
func BoxInt32(v int32) Object {
	return Box(uint64(uint32(v)))
}

// UnboxInt32 returns the value of a boxed scalar Lean Int32.
func UnboxInt32(o Object) int32 {
	return int32(uint32(Unbox(o)))
}

// BoxInt64 allocates a boxed Lean Int64 object, owned by the caller.
func BoxInt64(v int64) (Object, error) {
	return liblean.BoxUint64(uint64(v))
}

// UnboxInt64 returns the value of a boxed Lean Int64 object, which it borrows.
func UnboxInt64(o Object) int64 {
	return int64(liblean.UnboxUint64(o))
}

// BoxFloat allocates a boxed Lean Float object, owned by the caller.
func BoxFloat(v float64) (Object, error) {
	return liblean.BoxFloat(v)
}

// UnboxFloat returns the value of a boxed Lean Float object, which it borrows.
func UnboxFloat(o Object) float64 {
	return liblean.UnboxFloat(o)
}

// BoxFloat32 allocates a boxed Lean Float32 object, owned by the caller.
func BoxFloat32(v float32) (Object, error) {
	return liblean.BoxFloat32(v)
}

// UnboxFloat32 returns the value of a boxed Lean Float32 object, which it borrows.
func UnboxFloat32(o Object) float32 {
	return liblean.UnboxFloat32(o)
}
