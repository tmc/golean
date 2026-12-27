package lean_test

import (
	"bytes"
	"errors"
	"fmt"
	"sync"
	"testing"

	"github.com/tmc/golean"
	"github.com/tmc/golean/liblean"
)

func TestByteArrayRoundTrip(t *testing.T) {
	need(t)

	allBytes := make([]byte, 256)
	for i := range allBytes {
		allBytes[i] = byte(i)
	}

	large := make([]byte, 1<<20) // 1 MiB with periodic embedded zeros
	for i := range large {
		if i%17 == 0 {
			large[i] = 0
		} else {
			large[i] = byte((i*31 + 7) & 0xff)
		}
	}

	tests := []struct {
		name string
		in   []byte
	}{
		{"nil", nil},
		{"empty", []byte{}},
		{"single_zero", []byte{0}},
		{"single_ff", []byte{0xff}},
		{"embedded_zeros", []byte{0, 1, 0, 0, 255, 0, 42, 0}},
		{"all_256_bytes", allBytes},
		{"large_1MiB", large},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			o, err := lean.NewByteArray(tt.in)
			if err != nil {
				t.Fatalf("NewByteArray: %v", err)
			}
			defer lean.Dec(o)

			if lean.IsScalar(o) {
				t.Fatalf("NewByteArray returned scalar %#x", o)
			}
			if tag := lean.Tag(o); tag != lean.TagScalarArray {
				t.Fatalf("Tag = %d, want %d", tag, lean.TagScalarArray)
			}
			if elemSize := liblean.SarrayElemSize(o); elemSize != 1 {
				t.Fatalf("SarrayElemSize = %d, want 1", elemSize)
			}
			if sz := liblean.SarraySize(o); sz != uint64(len(tt.in)) {
				t.Fatalf("SarraySize = %d, want %d", sz, len(tt.in))
			}

			got, err := lean.ByteArray(o)
			if err != nil {
				t.Fatalf("ByteArray: %v", err)
			}
			if got == nil {
				t.Fatal("ByteArray returned nil slice, want non-nil")
			}
			if !bytes.Equal(got, tt.in) {
				t.Fatalf("ByteArray mismatch: got len %d, want len %d", len(got), len(tt.in))
			}
		})
	}
}

func TestByteArrayMutationIndependence(t *testing.T) {
	need(t)

	orig := []byte{1, 2, 0, 3, 4, 0, 255}
	src := append([]byte(nil), orig...)

	o, err := lean.NewByteArray(src)
	if err != nil {
		t.Fatalf("NewByteArray: %v", err)
	}
	defer lean.Dec(o)

	// Mutating the caller's input slice must not affect the Lean ByteArray.
	for i := range src {
		src[i] ^= 0xff
	}

	got1, err := lean.ByteArray(o)
	if err != nil {
		t.Fatalf("ByteArray (1): %v", err)
	}
	if !bytes.Equal(got1, orig) {
		t.Fatalf("after mutating input: got %v, want %v", got1, orig)
	}

	// Mutating the returned Go slice must not affect the Lean ByteArray.
	for i := range got1 {
		got1[i] = 0xaa
	}

	got2, err := lean.ByteArray(o)
	if err != nil {
		t.Fatalf("ByteArray (2): %v", err)
	}
	if !bytes.Equal(got2, orig) {
		t.Fatalf("after mutating output: got %v, want %v", got2, orig)
	}
}

func TestByteArrayInvalidScalars(t *testing.T) {
	tests := []struct {
		name string
		obj  lean.Object
	}{
		{"zero", 0},
		{"box_0", lean.Box(0)},
		{"box_1", lean.Box(1)},
		{"box_sarray_tag", lean.Box(lean.TagScalarArray)},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			got, err := lean.ByteArray(tt.obj)
			if err == nil {
				t.Fatalf("ByteArray(%#x) succeeded with %v, want error", tt.obj, got)
			}
		})
	}
}

func TestByteArrayInvalidHeapObjects(t *testing.T) {
	need(t)

	t.Run("string", func(t *testing.T) {
		s := newString(t, "not a byte array")
		defer lean.Dec(s)
		if got, err := lean.ByteArray(s); err == nil {
			t.Fatalf("ByteArray(String) succeeded with %v, want error", got)
		}
	})

	t.Run("constructor", func(t *testing.T) {
		c, err := liblean.AllocCtor(0, 0, 8)
		if err != nil {
			t.Fatal(err)
		}
		defer lean.Dec(c)
		if got, err := lean.ByteArray(c); err == nil {
			t.Fatalf("ByteArray(Ctor) succeeded with %v, want error", got)
		}
	})

	t.Run("sarray_elem_size_4", func(t *testing.T) {
		sa, err := liblean.AllocSarray(4, 2, 2)
		if err != nil {
			t.Fatal(err)
		}
		defer lean.Dec(sa)
		if got, err := lean.ByteArray(sa); err == nil {
			t.Fatalf("ByteArray(Sarray elem_size=4) succeeded with %v, want error", got)
		}
	})

	t.Run("sarray_elem_size_8", func(t *testing.T) {
		sa, err := liblean.AllocSarray(8, 1, 1)
		if err != nil {
			t.Fatal(err)
		}
		defer lean.Dec(sa)
		if got, err := lean.ByteArray(sa); err == nil {
			t.Fatalf("ByteArray(Sarray elem_size=8) succeeded with %v, want error", got)
		}
	})
}

func TestByteArrayLifetimeStress(t *testing.T) {
	need(t)

	sizes := []int{0, 1, 7, 64, 4096}
	for i := range 2500 {
		sz := sizes[i%len(sizes)]
		in := make([]byte, sz)
		for j := range in {
			in[j] = byte((i + j) & 0xff)
		}
		o, err := lean.NewByteArray(in)
		if err != nil {
			t.Fatalf("iter %d: NewByteArray: %v", i, err)
		}
		lean.Inc(o)
		got, err := lean.ByteArray(o)
		if err != nil {
			lean.Dec(o)
			lean.Dec(o)
			t.Fatalf("iter %d: ByteArray: %v", i, err)
		}
		if !bytes.Equal(got, in) {
			lean.Dec(o)
			lean.Dec(o)
			t.Fatalf("iter %d: mismatch", i)
		}
		lean.Dec(o)
		lean.Dec(o)
	}

	var wg sync.WaitGroup
	for g := range 8 {
		wg.Go(func() {
			for i := range 400 {
				in := []byte{byte(g), 0, byte(i), byte(i >> 8), 0, 0xff}
				o, err := lean.NewByteArray(in)
				if err != nil {
					t.Errorf("goroutine %d iter %d: NewByteArray: %v", g, i, err)
					return
				}
				got, err := lean.ByteArray(o)
				lean.Dec(o)
				if err != nil || !bytes.Equal(got, in) {
					t.Errorf("goroutine %d iter %d: ByteArray = (%v, %v), want %v", g, i, got, err, in)
					return
				}
			}
		})
	}
	wg.Wait()
}

func ExampleNewByteArray() {
	if err := lean.Initialize(); err != nil && !errors.Is(err, lean.ErrInitialized) {
		fmt.Println(err)
		return
	}
	data := []byte{1, 0, 255}
	obj, err := lean.NewByteArray(data)
	if err != nil {
		fmt.Println(err)
		return
	}
	defer lean.Dec(obj)
	data[0] = 2
	fmt.Println(lean.ByteArray(obj))
	// Output: [1 0 255] <nil>
}

func ExampleByteArray() {
	// A boxed scalar is not a byte array.
	_, err := lean.ByteArray(lean.Box(3))
	fmt.Println(err != nil)
	// Output: true
}
