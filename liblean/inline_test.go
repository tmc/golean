package liblean

import (
	"fmt"
	"math"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"testing"

	"github.com/ebitengine/purego"
)

// inlineRounds is the number of random inputs each case tries.
const inlineRounds = 2000

// An inlineCase compares one translated inline function with lean.h's C.
type inlineCase struct {
	name string
	run  func(t *testing.T, x *inlineShim, r *rand.Rand)
}

// inlineShim is a shared library built from lean.h with the toolchain's
// C compiler: the generated shim, which calls each inline function from
// C, and helpers that build and compare objects in C.
type inlineShim struct {
	h      uintptr
	mkNat  func(string) Object
	mkInt  func(string) Object
	objEq  func(Object, Object) int32
	decObj func(Object)
	assert func() int32
}

const shimHelpers = `
// A failed assertion in lean.h only sets a flag, so the harness can skip
// inputs that violate a function's precondition.
static int ix_assert_failed;
#define assert(expr) { if (!(expr)) ix_assert_failed = 1; }
#include <lean/lean.h>
#include <string.h>

int ix_take_assert(void) { int r = ix_assert_failed; ix_assert_failed = 0; return r; }

int ix_obj_eq(b_lean_obj_arg a, b_lean_obj_arg b) {
	if (lean_is_scalar(a) || lean_is_scalar(b)) return a == b;
	unsigned t = lean_ptr_tag(a);
	if (t != lean_ptr_tag(b)) return 0;
	if (t == LeanMPZ) return lean_int_big_eq(a, b);
	if (t == LeanString) return lean_string_eq(a, b);
	if (t <= LeanMaxCtorTag) {
		unsigned n = lean_ctor_num_objs(a);
		if (n != lean_ctor_num_objs(b)) return 0;
		for (unsigned i = 0; i < n; i++)
			if (!ix_obj_eq(lean_ctor_get(a, i), lean_ctor_get(b, i))) return 0;
		size_t size = lean_object_byte_size(a);
		if (size != lean_object_byte_size(b)) return 0;
		size_t off = sizeof(lean_ctor_object) + n * sizeof(void *);
		return memcmp((char *)a + off, (char *)b + off, size - off) == 0;
	}
	return 0;
}

lean_obj_res ix_nat(char const *s) { return lean_cstr_to_nat(s); }

lean_obj_res ix_int(char const *s) {
	if (s[0] != '-') return lean_nat_to_int(lean_cstr_to_nat(s));
	lean_object *i = lean_nat_to_int(lean_cstr_to_nat(s + 1));
	lean_object *r = lean_int_neg(i);
	lean_dec(i);
	return r;
}

void ix_dec(lean_obj_arg o) { lean_dec(o); }
`

var buildShim = sync.OnceValues(func() (*inlineShim, error) {
	prefix, err := exec.Command("lean", "--print-prefix").Output()
	if err != nil {
		return nil, errNoLean
	}
	libdir, err := exec.Command("lean", "--print-libdir").Output()
	if err != nil {
		return nil, errNoLean
	}
	ld := strings.TrimSpace(string(libdir))
	name := "libleanshared.so"
	if runtime.GOOS == "darwin" {
		name = "libleanshared.dylib"
	}
	if err := Load(filepath.Join(ld, name)); err != nil {
		return nil, err
	}
	// lean.h does not declare the runtime initializer, so liblean has no
	// binding for it.
	rt, err := purego.Dlopen(filepath.Join(ld, name), purego.RTLD_NOW|purego.RTLD_GLOBAL)
	if err != nil {
		return nil, err
	}
	var initRuntime func()
	purego.RegisterLibFunc(&initRuntime, rt, "lean_initialize_runtime_module")
	initRuntime()
	dir, err := os.MkdirTemp("", "leanshim")
	if err != nil {
		return nil, err
	}
	src := filepath.Join(dir, "shim.c")
	if err := os.WriteFile(src, []byte(shimHelpers+inlineShimSource), 0o666); err != nil {
		return nil, err
	}
	lib := filepath.Join(dir, "libshim.so")
	// -ffp-contract=off: the reference rounds each operation, as Go does.
	cmd := exec.Command("cc", "-shared", "-fPIC", "-O1", "-ffp-contract=off", "-w",
		"-I", filepath.Join(strings.TrimSpace(string(prefix)), "include"),
		"-o", lib, src, "-L"+ld, "-lleanshared", "-Wl,-rpath,"+ld)
	if out, err := cmd.CombinedOutput(); err != nil {
		return nil, fmt.Errorf("cc: %v\n%s", err, out)
	}
	h, err := purego.Dlopen(lib, purego.RTLD_NOW|purego.RTLD_LOCAL)
	os.RemoveAll(dir) // the library stays mapped
	if err != nil {
		return nil, err
	}
	x := &inlineShim{h: h}
	purego.RegisterLibFunc(&x.mkNat, h, "ix_nat")
	purego.RegisterLibFunc(&x.mkInt, h, "ix_int")
	purego.RegisterLibFunc(&x.objEq, h, "ix_obj_eq")
	purego.RegisterLibFunc(&x.decObj, h, "ix_dec")
	purego.RegisterLibFunc(&x.assert, h, "ix_take_assert")
	return x, nil
})

var errNoLean = fmt.Errorf("lean toolchain not on PATH")

// TestInline checks each translated inline function against lean.h's C
// on random and boundary inputs.
func TestInline(t *testing.T) {
	if testing.Short() {
		t.Skip("short: compiles the C comparison library")
	}
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("cc not on PATH")
	}
	x, err := buildShim()
	if err == errNoLean {
		t.Skip(err)
	} else if err != nil {
		t.Fatal(err)
	}
	for i, c := range inlineCases {
		t.Run(c.name, func(t *testing.T) {
			c.run(t, x, rand.New(rand.NewPCG(uint64(i), 1)))
		})
	}
}

func (x *inlineShim) bind(t *testing.T, fn any, sym string) {
	t.Helper()
	purego.RegisterLibFunc(fn, x.h, sym)
}

func (x *inlineShim) nat(s string) Object { return x.mkNat(s) }
func (x *inlineShim) int(s string) Object { return x.mkInt(s) }
func (x *inlineShim) dec(o Object)        { x.decObj(o) }

// asserted reports whether the last C call failed one of lean.h's
// assertions, and clears the flag.
func (x *inlineShim) asserted() bool { return x.assert() != 0 }

// genNat returns the decimal digits of a natural number: small, near
// the largest boxed value 2^63-1, a random 64-bit value or a big one.
func (x *inlineShim) genNat(r *rand.Rand) string {
	switch r.IntN(5) {
	case 0, 1:
		return strconv.FormatUint(r.Uint64N(1000), 10)
	case 2:
		return strconv.FormatUint(1<<63-1-4+r.Uint64N(8), 10)
	case 3:
		return strconv.FormatUint(r.Uint64()>>r.UintN(64), 10)
	}
	var b strings.Builder
	b.WriteByte(byte('1' + r.IntN(9)))
	for range 19 + r.IntN(30) {
		b.WriteByte(byte('0' + r.IntN(10)))
	}
	return b.String()
}

// genInt returns the digits of an integer, often near the boxed range
// limits ±2^31.
func (x *inlineShim) genInt(r *rand.Rand) string {
	var s string
	if r.IntN(3) == 0 {
		s = strconv.FormatInt(1<<31-4+r.Int64N(8), 10)
	} else {
		s = x.genNat(r)
	}
	if r.IntN(2) == 0 && s != "0" {
		s = "-" + s
	}
	return s
}

// gen returns a random value of T, often a boundary one.
func gen[T any](r *rand.Rand) T {
	var zero T
	var v any
	bits := r.Uint64()
	if r.IntN(3) == 0 {
		edge := []uint64{0, 1, 2, ^uint64(0), ^uint64(0) - 1, 1 << 63, 1<<63 - 1, 1 << 31, 1<<31 - 1, 1 << 15, 1<<15 - 1, 1 << 7, 1<<7 - 1, 255, 65535, 1 << 32, 1<<32 - 1}
		bits = edge[r.IntN(len(edge))]
	} else if r.IntN(2) == 0 {
		bits >>= r.UintN(64)
	}
	switch any(zero).(type) {
	case bool:
		v = bits&1 == 1
	case int8:
		v = int8(bits)
	case int16:
		v = int16(bits)
	case int32:
		v = int32(bits)
	case int64:
		v = int64(bits)
	case uint8:
		v = uint8(bits)
	case uint16:
		v = uint16(bits)
	case uint32:
		v = uint32(bits)
	case uint64:
		v = bits
	case float32:
		v = float32(genFloat(r))
		if r.IntN(4) == 0 {
			v = math.Float32frombits(uint32(r.Uint64()))
		}
	case float64:
		v = genFloat(r)
	default:
		panic(fmt.Sprintf("gen: no generator for %T", zero))
	}
	return v.(T)
}

func genFloat(r *rand.Rand) float64 {
	special := []float64{0, math.Copysign(0, -1), 1, -1, 0.5, -0.5, 1.5, 2.5, -2.5, 255, 255.5, 256, 65535.5,
		1 << 31, 1 << 32, 1 << 53, 1 << 63, 1 << 64, -(1 << 63), math.MaxFloat64, math.SmallestNonzeroFloat64,
		math.MaxFloat32, math.Inf(1), math.Inf(-1), math.NaN()}
	switch r.IntN(4) {
	case 0:
		return special[r.IntN(len(special))]
	case 1:
		return math.Float64frombits(r.Uint64())
	case 2:
		return float64(int64(r.Uint64()>>r.UintN(64))) * float64(1-2*r.IntN(2))
	}
	return (r.Float64() - 0.5) * math.Pow(2, float64(r.IntN(140)-70))
}

// check reports a difference between the Go and C results.
func check[T comparable](t *testing.T, name string, got, want T, args ...any) {
	t.Helper()
	if !same(got, want) {
		t.Fatalf("%s%v = %v, C = %v", name, args, got, want)
	}
}

func same[T comparable](a, b T) bool {
	switch a := any(a).(type) {
	case float64:
		b := any(b).(float64)
		return math.Float64bits(a) == math.Float64bits(b) || math.IsNaN(a) && math.IsNaN(b)
	case float32:
		b := any(b).(float32)
		return math.Float32bits(a) == math.Float32bits(b) || a != a && b != b
	}
	return a == b
}

// checkObject compares two object results in C and releases them if the
// caller owns them.
func (x *inlineShim) checkObject(t *testing.T, name string, got, want Object, owned bool, args ...any) {
	t.Helper()
	eq := x.objEq(got, want) != 0
	if owned {
		x.dec(got)
		x.dec(want)
	}
	if !eq {
		t.Fatalf("%s%v: Go and C results differ (%#x, %#x)", name, args, got, want)
	}
}
