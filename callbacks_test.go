package lean_test

import (
	"errors"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"testing"

	"github.com/tmc/golean"
	"github.com/tmc/golean/liblean"
)

func buildLeanList(items []lean.Object) (lean.Object, error) {
	list := lean.Box(0) // List.nil
	for i := len(items) - 1; i >= 0; i-- {
		node, err := liblean.AllocCtor(1, 2, 0) // List.cons
		if err != nil {
			lean.Dec(list)
			for j := i; j >= 0; j-- {
				lean.Dec(items[j])
			}
			return 0, err
		}
		liblean.CtorSet(node, 0, items[i])
		liblean.CtorSet(node, 1, list)
		list = node
	}
	return list, nil
}

func readNatList(list lean.Object) []uint64 {
	var out []uint64
	cur := list
	for !lean.IsScalar(cur) && lean.Tag(cur) == 1 {
		out = append(out, lean.Unbox(lean.Field(cur, 0)))
		cur = lean.Field(cur, 1)
	}
	return out
}

func readStringList(list lean.Object) []string {
	var out []string
	cur := list
	for !lean.IsScalar(cur) && lean.Tag(cur) == 1 {
		out = append(out, lean.String(lean.Field(cur, 0)))
		cur = lean.Field(cur, 1)
	}
	return out
}

func TestCallbacks(t *testing.T) {
	withCallbackRuntime(t, func(t *testing.T, f *callbackLibFuncs) {
		t.Run("ListMapNat", func(t *testing.T) {
			cb, err := lean.NewCallback(func(args ...lean.Object) (lean.Object, error) {
				return lean.Box(lean.Unbox(args[0]) * 2), nil
			}, 1)
			if err != nil {
				t.Fatal(err)
			}
			defer cb.Close()

			fnObj, err := cb.Closure()
			if err != nil {
				t.Fatal(err)
			}
			xs, err := buildLeanList([]lean.Object{lean.Box(1), lean.Box(2), lean.Box(3), lean.Box(4), lean.Box(5)})
			if err != nil {
				lean.Dec(fnObj)
				t.Fatal(err)
			}
			res := f.mapNat(fnObj, xs)
			defer lean.Dec(res)
			got := readNatList(res)
			want := []uint64{2, 4, 6, 8, 10}
			if !slices.Equal(got, want) {
				t.Fatalf("mapNat = %v, want %v", got, want)
			}
		})

		t.Run("ListMapString", func(t *testing.T) {
			cb, err := lean.NewCallback(func(args ...lean.Object) (lean.Object, error) {
				return lean.NewString(strings.ToUpper(lean.String(args[0])))
			}, 1)
			if err != nil {
				t.Fatal(err)
			}
			defer cb.Close()

			fnObj, err := cb.Closure()
			if err != nil {
				t.Fatal(err)
			}
			xs, err := buildLeanList([]lean.Object{
				newString(t, "hello"),
				newString(t, "golean"),
				newString(t, "λ"),
			})
			if err != nil {
				lean.Dec(fnObj)
				t.Fatal(err)
			}
			res := f.mapStr(fnObj, xs)
			defer lean.Dec(res)
			got := readStringList(res)
			want := []string{"HELLO", "GOLEAN", "Λ"}
			if !slices.Equal(got, want) {
				t.Fatalf("mapStr = %v, want %v", got, want)
			}
		})

		t.Run("AllArities1To8", func(t *testing.T) {
			sum := func(args ...lean.Object) (lean.Object, error) {
				var total uint64
				for _, a := range args {
					total += lean.Unbox(a)
				}
				return lean.Box(total), nil
			}
			for arity := 1; arity <= 8; arity++ {
				cb, err := lean.NewCallback(sum, arity)
				if err != nil {
					t.Fatalf("arity %d: %v", arity, err)
				}
				fnObj, err := cb.Closure()
				if err != nil {
					cb.Close()
					t.Fatal(err)
				}
				var got uint64
				switch arity {
				case 1:
					got = lean.Unbox(f.call1(fnObj, lean.Box(1)))
				case 2:
					got = lean.Unbox(f.call2(fnObj, lean.Box(1), lean.Box(2)))
				case 3:
					got = lean.Unbox(f.call3(fnObj, lean.Box(1), lean.Box(2), lean.Box(3)))
				case 4:
					got = lean.Unbox(f.call4(fnObj, lean.Box(1), lean.Box(2), lean.Box(3), lean.Box(4)))
				case 5:
					got = lean.Unbox(f.call5(fnObj, lean.Box(1), lean.Box(2), lean.Box(3), lean.Box(4), lean.Box(5)))
				case 6:
					got = lean.Unbox(f.call6(fnObj, lean.Box(1), lean.Box(2), lean.Box(3), lean.Box(4), lean.Box(5), lean.Box(6)))
				case 7:
					got = lean.Unbox(f.call7(fnObj, lean.Box(1), lean.Box(2), lean.Box(3), lean.Box(4), lean.Box(5), lean.Box(6), lean.Box(7)))
				case 8:
					got = lean.Unbox(f.call8(fnObj, lean.Box(1), lean.Box(2), lean.Box(3), lean.Box(4), lean.Box(5), lean.Box(6), lean.Box(7), lean.Box(8)))
				}
				cb.Close()
				want := uint64(arity * (arity + 1) / 2)
				if got != want {
					t.Fatalf("arity %d sum = %d, want %d", arity, got, want)
				}
			}
		})

		t.Run("TrampolinePoolNoSlotLeak", func(t *testing.T) {
			// purego caps NewCallback slots at ~2000 per process; creating and
			// closing 2500 callbacks proves the static trampoline pool reuses slots.
			var last *lean.Callback
			for i := range 2500 {
				v := uint64(i)
				cb, err := lean.NewCallback(func(args ...lean.Object) (lean.Object, error) {
					return lean.Box(lean.Unbox(args[0]) + v), nil
				}, 1)
				if err != nil {
					t.Fatalf("NewCallback %d: %v", i, err)
				}
				if i < 2499 {
					if err := cb.Close(); err != nil {
						t.Fatal(err)
					}
				} else {
					last = cb
				}
			}
			defer last.Close()
			fnObj, err := last.Closure()
			if err != nil {
				t.Fatal(err)
			}
			if got := lean.Unbox(f.call1(fnObj, lean.Box(1))); got != 2500 {
				t.Fatalf("2500th callback = %d, want 2500", got)
			}
		})

		t.Run("HigherOrderReturnsClosure", func(t *testing.T) {
			mk, err := lean.NewCallback(func(args ...lean.Object) (lean.Object, error) {
				base := lean.Unbox(args[0])
				// Return a Lean-constructed closure back to Lean.
				return lean.IOResult(f.makeAdder(lean.Box(base)))
			}, 1)
			if err != nil {
				t.Fatal(err)
			}
			defer mk.Close()

			mkObj, err := mk.Closure()
			if err != nil {
				t.Fatal(err)
			}
			got := lean.Unbox(f.higherOrder(mkObj, lean.Box(30), lean.Box(12)))
			if got != 42 {
				t.Fatalf("higherOrder(30, 12) = %d, want 42", got)
			}
		})

		t.Run("IOCallback", func(t *testing.T) {
			cb0, err := lean.NewIOCallback(func(args ...lean.Object) (lean.Object, error) {
				if len(args) != 0 {
					t.Errorf("0-arg IO callback got %d args", len(args))
				}
				return lean.Box(99), nil
			}, 0)
			if err != nil {
				t.Fatal(err)
			}
			defer cb0.Close()
			obj0, err := cb0.Closure()
			if err != nil {
				t.Fatal(err)
			}
			v0, err := lean.IOResult(f.runIO0(obj0))
			if err != nil || lean.Unbox(v0) != 99 {
				t.Fatalf("runIO0 = (%d, %v), want (99, nil)", lean.Unbox(v0), err)
			}

			cb1, err := lean.NewIOCallback(func(args ...lean.Object) (lean.Object, error) {
				x := lean.Unbox(args[0])
				if x == 0 {
					return 0, errors.New("zero rejected")
				}
				return lean.Box(x + 10), nil
			}, 1)
			if err != nil {
				t.Fatal(err)
			}
			defer cb1.Close()

			obj1, err := cb1.Closure()
			if err != nil {
				t.Fatal(err)
			}
			v1, err := lean.IOResult(f.runIO1(obj1, lean.Box(5)))
			if err != nil || lean.Unbox(v1) != 15 {
				t.Fatalf("runIO1(5) = (%d, %v)", lean.Unbox(v1), err)
			}

			obj1Err, err := cb1.Closure()
			if err != nil {
				t.Fatal(err)
			}
			_, err = lean.IOResult(f.runIO1(obj1Err, lean.Box(0)))
			var leanErr *lean.Error
			if !errors.As(err, &leanErr) || !strings.Contains(leanErr.Message, "zero rejected") {
				t.Fatalf("runIO1(0) error = %v", err)
			}

			objCatch, err := cb1.Closure()
			if err != nil {
				t.Fatal(err)
			}
			msgObj, err := lean.IOResult(f.catchIO(objCatch, lean.Box(0)))
			if err != nil {
				t.Fatal(err)
			}
			defer lean.Dec(msgObj)
			if got := lean.String(msgObj); !strings.Contains(got, "err:") || !strings.Contains(got, "zero rejected") {
				t.Fatalf("catchIO = %q", got)
			}
		})

		t.Run("ExceptCallback", func(t *testing.T) {
			cb, err := lean.NewExceptCallback(func(args ...lean.Object) (lean.Object, error) {
				x := lean.Unbox(args[0])
				if x > 10 {
					return 0, errors.New("too large")
				}
				return lean.Box(x * 3), nil
			}, 1)
			if err != nil {
				t.Fatal(err)
			}
			defer cb.Close()

			okObj, err := cb.Closure()
			if err != nil {
				t.Fatal(err)
			}
			resOK := f.runExcept(okObj, lean.Box(4))
			defer lean.Dec(resOK)
			if lean.Tag(resOK) != 1 || lean.Unbox(lean.Field(resOK, 0)) != 12 {
				t.Fatalf("runExcept(4) tag=%d field=%d", lean.Tag(resOK), lean.Unbox(lean.Field(resOK, 0)))
			}

			errObj, err := cb.Closure()
			if err != nil {
				t.Fatal(err)
			}
			resErr := f.runExcept(errObj, lean.Box(20))
			defer lean.Dec(resErr)
			if lean.Tag(resErr) != 0 || lean.String(lean.Field(resErr, 0)) != "too large" {
				t.Fatalf("runExcept(20) tag=%d err=%q", lean.Tag(resErr), lean.String(lean.Field(resErr, 0)))
			}
		})

		t.Run("ClosedCallbackSafety", func(t *testing.T) {
			// Pure closed callback
			var pureCalls atomic.Int64
			pureCB, err := lean.NewCallback(func(args ...lean.Object) (lean.Object, error) {
				pureCalls.Add(1)
				return lean.Box(123), nil
			}, 1)
			if err != nil {
				t.Fatal(err)
			}
			pureObj, err := pureCB.Closure()
			if err != nil {
				t.Fatal(err)
			}
			if err := pureCB.Close(); err != nil {
				t.Fatal(err)
			}
			if err := pureCB.Close(); err != nil {
				t.Fatalf("second Close = %v", err)
			}
			if _, err := pureCB.Closure(); !errors.Is(err, lean.ErrCallbackClosed) {
				t.Fatalf("Closure after Close = %v", err)
			}
			// Invoke stale closure passed to Lean with a heap String arg.
			if got := f.callStringTwice(pureObj, newString(t, "unused-arg")); got != lean.Box(0) {
				t.Fatalf("closed pure callback returned %#x, want Box(0)", got)
			}
			if pureCalls.Load() != 0 {
				t.Fatalf("closed callback fn ran %d times", pureCalls.Load())
			}

			// IO closed callback
			ioCB, err := lean.NewIOCallback(func(args ...lean.Object) (lean.Object, error) {
				return lean.Box(1), nil
			}, 1)
			if err != nil {
				t.Fatal(err)
			}
			ioObj, err := ioCB.Closure()
			if err != nil {
				t.Fatal(err)
			}
			ioCB.Close()
			msgObj, err := lean.IOResult(f.catchIO(ioObj, lean.Box(7)))
			if err != nil {
				t.Fatal(err)
			}
			defer lean.Dec(msgObj)
			if got := lean.String(msgObj); !strings.Contains(got, "err:") || !strings.Contains(got, "closed") {
				t.Fatalf("closed IO callback = %q", got)
			}

			// Except closed callback
			excCB, err := lean.NewExceptCallback(func(args ...lean.Object) (lean.Object, error) {
				return lean.Box(1), nil
			}, 1)
			if err != nil {
				t.Fatal(err)
			}
			excObj, err := excCB.Closure()
			if err != nil {
				t.Fatal(err)
			}
			excCB.Close()
			resExc := f.runExcept(excObj, lean.Box(7))
			defer lean.Dec(resExc)
			if lean.Tag(resExc) != 0 || !strings.Contains(lean.String(lean.Field(resExc, 0)), "closed") {
				t.Fatalf("closed Except callback tag=%d msg=%q", lean.Tag(resExc), lean.String(lean.Field(resExc, 0)))
			}
		})

		t.Run("PanicRecoverySafety", func(t *testing.T) {
			pureCB, err := lean.NewCallback(func(args ...lean.Object) (lean.Object, error) {
				panic("pure boom")
			}, 1)
			if err != nil {
				t.Fatal(err)
			}
			defer pureCB.Close()
			pureObj, err := pureCB.Closure()
			if err != nil {
				t.Fatal(err)
			}
			if got := f.callStringTwice(pureObj, newString(t, "heap-arg")); got != lean.Box(0) {
				t.Fatalf("panicked pure callback returned %#x, want Box(0)", got)
			}
			if pureCB.Err() == nil || !strings.Contains(pureCB.Err().Error(), "pure boom") {
				t.Fatalf("pureCB.Err() = %v", pureCB.Err())
			}

			ioCB, err := lean.NewIOCallback(func(args ...lean.Object) (lean.Object, error) {
				panic("io boom")
			}, 1)
			if err != nil {
				t.Fatal(err)
			}
			defer ioCB.Close()
			ioObj, err := ioCB.Closure()
			if err != nil {
				t.Fatal(err)
			}
			msgObj, err := lean.IOResult(f.catchIO(ioObj, lean.Box(1)))
			if err != nil {
				t.Fatal(err)
			}
			defer lean.Dec(msgObj)
			if got := lean.String(msgObj); !strings.Contains(got, "err:") || !strings.Contains(got, "io boom") {
				t.Fatalf("panicked IO callback = %q", got)
			}
			if ioCB.Err() == nil || !strings.Contains(ioCB.Err().Error(), "io boom") {
				t.Fatalf("ioCB.Err() = %v", ioCB.Err())
			}

			excCB, err := lean.NewExceptCallback(func(args ...lean.Object) (lean.Object, error) {
				panic("except boom")
			}, 1)
			if err != nil {
				t.Fatal(err)
			}
			defer excCB.Close()
			excObj, err := excCB.Closure()
			if err != nil {
				t.Fatal(err)
			}
			resExc := f.runExcept(excObj, lean.Box(1))
			defer lean.Dec(resExc)
			if lean.Tag(resExc) != 0 || !strings.Contains(lean.String(lean.Field(resExc, 0)), "except boom") {
				t.Fatalf("panicked Except callback tag=%d msg=%q", lean.Tag(resExc), lean.String(lean.Field(resExc, 0)))
			}
			if excCB.Err() == nil || !strings.Contains(excCB.Err().Error(), "except boom") {
				t.Fatalf("excCB.Err() = %v", excCB.Err())
			}
		})

		t.Run("ForeignThreadsTaskSpawn", func(t *testing.T) {
			cb, err := lean.NewCallback(func(args ...lean.Object) (lean.Object, error) {
				x := lean.Unbox(args[0])
				return lean.Box(x*x + 1), nil
			}, 1)
			if err != nil {
				t.Fatal(err)
			}
			defer cb.Close()

			fnObj, err := cb.Closure()
			if err != nil {
				t.Fatal(err)
			}
			const count = 32
			arr, err := lean.IOResult(f.spawnTasks(fnObj, lean.Box(count)))
			if err != nil {
				t.Fatal(err)
			}
			defer lean.Dec(arr)
			if sz := liblean.ArraySize(arr); sz != count {
				t.Fatalf("ArraySize = %d, want %d", sz, count)
			}
			for i := range uint64(count) {
				got := lean.Unbox(liblean.ArrayGetCore(arr, i))
				want := i*i + 1
				if got != want {
					t.Fatalf("task[%d] = %d, want %d", i, got, want)
				}
			}
		})

		t.Run("RoundTripClosureWrapCallback", func(t *testing.T) {
			cb, err := lean.NewCallback(func(args ...lean.Object) (lean.Object, error) {
				return lean.Box(lean.Unbox(args[0]) + lean.Unbox(args[1])), nil
			}, 2)
			if err != nil {
				t.Fatal(err)
			}
			defer cb.Close()

			obj, err := cb.Closure()
			if err != nil {
				t.Fatal(err)
			}
			defer lean.Dec(obj)

			c, err := lean.WrapClosure(obj)
			if err != nil {
				t.Fatal(err)
			}
			defer c.Close()

			var wg sync.WaitGroup
			for g := range 8 {
				wg.Go(func() {
					for i := range 100 {
						a, b := uint64(g), uint64(i)
						res, err := c.Call(lean.Box(a), lean.Box(b))
						if err != nil {
							t.Errorf("Call: %v", err)
							return
						}
						if got := lean.Unbox(res); got != a+b {
							t.Errorf("got %d, want %d", got, a+b)
							return
						}
					}
				})
			}
			wg.Wait()
		})

		t.Run("NoLeakCallbackStrings", func(t *testing.T) {
			cb, err := lean.NewCallback(func(args ...lean.Object) (lean.Object, error) {
				return lean.Box(uint64(len(lean.String(args[0])))), nil
			}, 1)
			if err != nil {
				t.Fatal(err)
			}
			defer cb.Close()

			runRounds := func(n int) {
				for range n {
					fnObj, err := cb.Closure()
					if err != nil {
						t.Fatal(err)
					}
					if got := lean.Unbox(f.callStringTwice(fnObj, newString(t, "leak-check"))); got != 20 {
						t.Fatalf("callStringTwice = %d, want 20", got)
					}
				}
			}
			runRounds(1000)
			before := maxRSS(t)
			runRounds(20000)
			if grew := maxRSS(t) - before; grew > 16<<20 {
				t.Fatalf("peak RSS grew %d MB over 20k callback string calls", grew>>20)
			}
		})
	})
}
