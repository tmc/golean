package lean_test

import (
	"errors"
	"fmt"
	"math"
	"math/big"
	"testing"

	"github.com/tmc/golean"
	"github.com/tmc/golean/liblean"
)

func TestScalarConvertShort(t *testing.T) {
	for _, v := range []int8{math.MinInt8, -42, -1, 0, 1, 42, math.MaxInt8} {
		o := lean.BoxInt8(v)
		if !lean.IsScalar(o) || lean.UnboxInt8(o) != v {
			t.Fatalf("Int8 round-trip %d failed: got %d (obj %#x)", v, lean.UnboxInt8(o), o)
		}
	}
	for _, v := range []int16{math.MinInt16, -1000, -1, 0, 1, 1000, math.MaxInt16} {
		o := lean.BoxInt16(v)
		if !lean.IsScalar(o) || lean.UnboxInt16(o) != v {
			t.Fatalf("Int16 round-trip %d failed: got %d (obj %#x)", v, lean.UnboxInt16(o), o)
		}
	}
	for _, v := range []int32{math.MinInt32, -100000, -1, 0, 1, 100000, math.MaxInt32} {
		o := lean.BoxInt32(v)
		if !lean.IsScalar(o) || lean.UnboxInt32(o) != v {
			t.Fatalf("Int32 round-trip %d failed: got %d (obj %#x)", v, lean.UnboxInt32(o), o)
		}
	}

	if _, err := lean.NewNat(nil); err == nil {
		t.Error("NewNat(nil) succeeded, want error")
	}
	if _, err := lean.NewNat(big.NewInt(-1)); err == nil {
		t.Error("NewNat(-1) succeeded, want error")
	}
	if _, err := lean.Nat(0); err == nil {
		t.Error("Nat(0) succeeded, want error")
	}
	if _, err := lean.NewInt(nil); err == nil {
		t.Error("NewInt(nil) succeeded, want error")
	}
	if _, err := lean.Int(0); err == nil {
		t.Error("Int(0) succeeded, want error")
	}
	if _, err := lean.Int(lean.Box(1 << 40)); err == nil {
		t.Error("Int(Box(1<<40)) succeeded, want error")
	}

	for _, v := range []uint64{0, 1, 42, 1<<63 - 1} {
		o, err := lean.NewNat(new(big.Int).SetUint64(v))
		if err != nil {
			t.Fatalf("NewNat(%d): %v", v, err)
		}
		got, err := lean.Nat(o)
		if err != nil || got.Uint64() != v {
			t.Fatalf("Nat(%d) = (%v, %v)", v, got, err)
		}
	}

	for _, v := range []int64{math.MinInt32, -1, 0, 1, math.MaxInt32} {
		o, err := lean.NewInt(big.NewInt(v))
		if err != nil {
			t.Fatalf("NewInt(%d): %v", v, err)
		}
		got, err := lean.Int(o)
		if err != nil || got.Int64() != v {
			t.Fatalf("Int(%d) = (%v, %v)", v, got, err)
		}
	}
}

func TestNatConvertNative(t *testing.T) {
	need(t)

	// Verify against Probe.fact(30) and Probe.nat_repr.
	fact30 := fact(lean.Box(30))
	defer lean.Dec(fact30)
	gotFact, err := lean.Nat(fact30)
	if err != nil {
		t.Fatalf("Nat(fact 30): %v", err)
	}
	wantFact, _ := new(big.Int).SetString("265252859812191058636308480000000", 10)
	if gotFact.Cmp(wantFact) != 0 {
		t.Fatalf("Nat(fact 30) = %s, want %s", gotFact, wantFact)
	}

	cases := []*big.Int{
		big.NewInt(0),
		big.NewInt(1),
		new(big.Int).SetUint64(1<<63 - 1),
		new(big.Int).SetUint64(1 << 63),
		new(big.Int).SetUint64(math.MaxUint64 - 1),
		new(big.Int).SetUint64(math.MaxUint64),
		new(big.Int).Add(new(big.Int).SetUint64(math.MaxUint64), big.NewInt(1)),
		new(big.Int).Lsh(big.NewInt(1), 128),
		new(big.Int).Sub(new(big.Int).Lsh(big.NewInt(1), 192), big.NewInt(1)),
	}
	huge, _ := new(big.Int).SetString("123456789012345678901234567890123456789012345678901234567890", 10)
	cases = append(cases, huge)

	for _, want := range cases {
		o, err := lean.NewNat(want)
		if err != nil {
			t.Fatalf("NewNat(%s): %v", want, err)
		}
		got, err := lean.Nat(o)
		if err != nil {
			lean.Dec(o)
			t.Fatalf("Nat(%s): %v", want, err)
		}
		if got.Cmp(want) != 0 {
			lean.Dec(o)
			t.Fatalf("Nat round-trip: got %s, want %s", got, want)
		}
		lean.Inc(o)
		repr := natRepr(o)
		if s := lean.String(repr); s != want.String() {
			lean.Dec(repr)
			lean.Dec(o)
			t.Fatalf("natRepr(%s) = %s", want, s)
		}
		lean.Dec(repr)
		lean.Dec(o)
	}

	// Invalid heap objects must be rejected cleanly before calling liblean.
	s := newString(t, "not a nat")
	defer lean.Dec(s)
	if _, err := lean.Nat(s); err == nil {
		t.Error("Nat(String) succeeded, want error")
	}
	negInt, err := lean.NewInt(new(big.Int).Neg(huge))
	if err != nil {
		t.Fatal(err)
	}
	defer lean.Dec(negInt)
	if _, err := lean.Nat(negInt); err == nil {
		t.Error("Nat(negative Int MPZ) succeeded, want error")
	}
}

func TestIntConvertNative(t *testing.T) {
	need(t)

	huge, _ := new(big.Int).SetString("98765432109876543210987654321098765432109876543210", 10)
	cases := []*big.Int{
		big.NewInt(0),
		big.NewInt(1),
		big.NewInt(-1),
		big.NewInt(math.MaxInt32),
		big.NewInt(math.MinInt32),
		big.NewInt(int64(math.MaxInt32) + 1),
		big.NewInt(int64(math.MinInt32) - 1),
		big.NewInt(math.MaxInt64),
		big.NewInt(math.MinInt64),
		new(big.Int).Add(big.NewInt(math.MaxInt64), big.NewInt(1)),
		new(big.Int).Sub(big.NewInt(math.MinInt64), big.NewInt(1)),
		huge,
		new(big.Int).Neg(huge),
	}
	for _, want := range cases {
		o, err := lean.NewInt(want)
		if err != nil {
			t.Fatalf("NewInt(%s): %v", want, err)
		}
		got, err := lean.Int(o)
		lean.Dec(o)
		if err != nil {
			t.Fatalf("Int(%s): %v", want, err)
		}
		if got.Cmp(want) != 0 {
			t.Fatalf("Int round-trip: got %s, want %s", got, want)
		}
	}

	s := newString(t, "not an int")
	defer lean.Dec(s)
	if _, err := lean.Int(s); err == nil {
		t.Error("Int(String) succeeded, want error")
	}
	c, err := liblean.AllocCtor(0, 0, 8)
	if err != nil {
		t.Fatal(err)
	}
	defer lean.Dec(c)
	if _, err := lean.Int(c); err == nil {
		t.Error("Int(Ctor) succeeded, want error")
	}
}

func TestBoxedSignedAndFloatNative(t *testing.T) {
	need(t)

	for _, v := range []int64{math.MinInt64, -1, 0, 1, math.MaxInt64} {
		o, err := lean.BoxInt64(v)
		if err != nil {
			t.Fatalf("BoxInt64(%d): %v", v, err)
		}
		if got := lean.UnboxInt64(o); got != v {
			lean.Dec(o)
			t.Fatalf("UnboxInt64(%d) = %d", v, got)
		}
		lean.Dec(o)
	}
	for _, v := range []float64{0, math.Copysign(0, -1), -1.5, 3.141592653589793, math.MaxFloat64, math.Inf(1), math.Inf(-1), math.NaN()} {
		o, err := lean.BoxFloat(v)
		if err != nil {
			t.Fatalf("BoxFloat(%v): %v", v, err)
		}
		got := lean.UnboxFloat(o)
		lean.Dec(o)
		if math.Float64bits(got) != math.Float64bits(v) && !(math.IsNaN(v) && math.IsNaN(got)) {
			t.Fatalf("UnboxFloat(%v) = %v", v, got)
		}
	}
	for _, v := range []float32{0, float32(math.Copysign(0, -1)), -2.25, math.MaxFloat32, float32(math.Inf(1)), float32(math.Inf(-1)), float32(math.NaN())} {
		o, err := lean.BoxFloat32(v)
		if err != nil {
			t.Fatalf("BoxFloat32(%v): %v", v, err)
		}
		got := lean.UnboxFloat32(o)
		lean.Dec(o)
		if math.Float32bits(got) != math.Float32bits(v) && !(math.IsNaN(float64(v)) && math.IsNaN(float64(got))) {
			t.Fatalf("UnboxFloat32(%v) = %v", v, got)
		}
	}
}

func ExampleNewNat() {
	o, err := lean.NewNat(big.NewInt(42))
	if err != nil {
		fmt.Println(err)
		return
	}
	n, err := lean.Nat(o)
	fmt.Println(n, err)
	// Output: 42 <nil>
}

func ExampleNewInt() {
	o, err := lean.NewInt(big.NewInt(-7))
	if err != nil {
		fmt.Println(err)
		return
	}
	n, err := lean.Int(o)
	fmt.Println(n, err)
	// Output: -7 <nil>
}

func ExampleBoxInt32() {
	o := lean.BoxInt32(-123)
	fmt.Println(lean.UnboxInt32(o))
	// Output: -123
}

func ExampleNat_invalid() {
	_, err := lean.Nat(0)
	fmt.Println(errors.Is(err, err), err != nil)
	// Output: true true
}
