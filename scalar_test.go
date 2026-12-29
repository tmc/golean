package lean_test

import (
	"sync"
	"testing"
)

func TestScalarConcurrent(t *testing.T) {
	need(t)
	var wg sync.WaitGroup
	for i := range uint64(16) {
		wg.Go(func() {
			for j := range uint64(1024) {
				a, b := ^i, j<<48
				if got := add(a, b); got != a+b {
					t.Errorf("add(%d,%d) = %d", a, b, got)
					return
				}
			}
		})
	}
	wg.Wait()
}

func TestScalarArguments(t *testing.T) {
	need(t)
	for _, v := range [][3]uint64{{0, 1, 2}, {3, 4, 5}, {1 << 62, 7, 1 << 63}, {^uint64(0), 2, 3}} {
		a, b, c := v[0], v[1], v[2]
		d, e := ^b, c|1
		if got := four(a, b, c, d); got != a*b+c-d {
			t.Fatalf("four(%d,%d,%d,%d) = %d", a, b, c, d, got)
		}
		if got := five(a, b, c, d, e); got != (a*b+c-d)*e {
			t.Fatalf("five(%d,%d,%d,%d,%d) = %d", a, b, c, d, e, got)
		}
		if got := mulAdd(a, b, c); got != a*b+c {
			t.Fatalf("mulAdd(%d, %d, %d) = %d", a, b, c, got)
		}
	}
}

func BenchmarkScalarTriple(b *testing.B) {
	need(b)
	b.ReportAllocs()
	var n uint64
	for b.Loop() {
		n = mulAdd(n, 3, 5)
	}
}
