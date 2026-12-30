package lean_test

import (
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"sync"
	"testing"

	"github.com/tmc/golean"
	"github.com/tmc/golean/liblean"
)

type callbackLibFuncs struct {
	makeAdder       func(lean.Object) lean.Object
	makeLinear      func(lean.Object, lean.Object) lean.Object
	makeJoin        func(uint8) lean.Object
	makeSum20       func(uint8) lean.Object
	mapNat          func(lean.Object, lean.Object) lean.Object
	mapStr          func(lean.Object, lean.Object) lean.Object
	call1           func(lean.Object, lean.Object) lean.Object
	call2           func(lean.Object, lean.Object, lean.Object) lean.Object
	call3           func(lean.Object, lean.Object, lean.Object, lean.Object) lean.Object
	call4           func(lean.Object, lean.Object, lean.Object, lean.Object, lean.Object) lean.Object
	call5           func(lean.Object, lean.Object, lean.Object, lean.Object, lean.Object, lean.Object) lean.Object
	call6           func(lean.Object, lean.Object, lean.Object, lean.Object, lean.Object, lean.Object, lean.Object) lean.Object
	call7           func(lean.Object, lean.Object, lean.Object, lean.Object, lean.Object, lean.Object, lean.Object, lean.Object) lean.Object
	call8           func(lean.Object, lean.Object, lean.Object, lean.Object, lean.Object, lean.Object, lean.Object, lean.Object, lean.Object) lean.Object
	higherOrder     func(lean.Object, lean.Object, lean.Object) lean.Object
	runIO0          func(lean.Object) lean.Object
	runIO1          func(lean.Object, lean.Object) lean.Object
	catchIO         func(lean.Object, lean.Object) lean.Object
	runExcept       func(lean.Object, lean.Object) lean.Object
	spawnTasks      func(lean.Object, lean.Object) lean.Object
	callStringTwice func(lean.Object, lean.Object) lean.Object
}

var (
	cbSetupOnce sync.Once
	cbFuncs     *callbackLibFuncs
	cbSetupErr  error
)

var buildCallbackLibOnce = sync.OnceValues(func() (string, error) {
	if _, err := exec.LookPath("lean"); err != nil {
		return "", errSkip
	}
	dir, err := os.MkdirTemp("", "leancallback")
	if err != nil {
		return "", err
	}
	cbBuildDir = dir
	c := filepath.Join(dir, "Callback.c")
	lib := filepath.Join(dir, "libcallback"+libSuffix())
	compile := exec.Command("lean", "-c", c, "Callback.lean")
	compile.Dir = "testdata"
	if out, err := compile.CombinedOutput(); err != nil {
		return "", errors.New("lean -c Callback.lean: " + err.Error() + "\n" + string(out))
	}
	libdir, err := leanOutput("--print-libdir")
	if err != nil {
		return "", err
	}
	cmd := exec.Command("leanc", "-DLEAN_EXPORTING", "-fPIC", "-shared", "-o", lib, c,
		"-L"+libdir, "-lleanshared", "-Wl,-rpath,"+libdir)
	if out, err := cmd.CombinedOutput(); err != nil {
		return "", errors.New("leanc Callback.c: " + err.Error() + "\n" + string(out))
	}
	return lib, nil
})

func buildCallbackSharedLib(t *testing.T) string {
	t.Helper()
	lib, err := buildCallbackLibOnce()
	if errors.Is(err, errSkip) {
		t.Skip(err)
	}
	if err != nil {
		t.Fatal(err)
	}
	return lib
}

func loadCallbackLib(lib string) (*callbackLibFuncs, error) {
	cbSetupOnce.Do(func() {
		l, err := lean.Open(lib)
		if err != nil {
			cbSetupErr = err
			return
		}
		f := &callbackLibFuncs{}
		for _, spec := range []struct {
			fn   any
			name string
		}{
			{&f.makeAdder, "cb_make_adder"},
			{&f.makeLinear, "cb_make_linear"},
			{&f.makeJoin, "cb_make_join"},
			{&f.makeSum20, "cb_make_sum20"},
			{&f.mapNat, "cb_map_nat"},
			{&f.mapStr, "cb_map_str"},
			{&f.call1, "cb_call1"},
			{&f.call2, "cb_call2"},
			{&f.call3, "cb_call3"},
			{&f.call4, "cb_call4"},
			{&f.call5, "cb_call5"},
			{&f.call6, "cb_call6"},
			{&f.call7, "cb_call7"},
			{&f.call8, "cb_call8"},
			{&f.higherOrder, "cb_higher_order"},
			{&f.runIO0, "cb_run_io0"},
			{&f.runIO1, "cb_run_io1"},
			{&f.catchIO, "cb_catch_io"},
			{&f.runExcept, "cb_run_except"},
			{&f.spawnTasks, "cb_spawn_tasks"},
			{&f.callStringTwice, "cb_call_string_twice"},
		} {
			if err := l.Func(spec.fn, spec.name); err != nil {
				cbSetupErr = err
				return
			}
		}
		if err := lean.Initialize(lean.Module{Library: l, Name: "Callback"}); err != nil {
			cbSetupErr = err
			return
		}
		cbFuncs = f
	})
	return cbFuncs, cbSetupErr
}

// withCallbackRuntime runs fn inside a process whose single lean.Initialize
// call loads testdata/Callback.lean, isolating it from Probe in lean_test.go.
func withCallbackRuntime(t *testing.T, fn func(t *testing.T, f *callbackLibFuncs)) {
	t.Helper()
	if lib := os.Getenv("GOLEAN_CALLBACK_LIB"); lib != "" {
		f, err := loadCallbackLib(lib)
		if err != nil {
			t.Fatal(err)
		}
		fn(t, f)
		return
	}
	if testing.Short() {
		t.Skip("short: builds the native Lean callback library")
	}
	lib := buildCallbackSharedLib(t)
	args := []string{"-test.run=^" + t.Name() + "$"}
	if testing.Verbose() {
		args = append(args, "-test.v")
	}
	cmd := exec.CommandContext(t.Context(), os.Args[0], args...)
	cmd.Env = append(os.Environ(), "GOLEAN_CALLBACK_LIB="+lib)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("callback subprocess failed: %v\n%s", err, out)
	}
}

func TestClosureValidation(t *testing.T) {
	if _, err := lean.WrapClosure(0); err == nil {
		t.Fatal("WrapClosure(0) succeeded")
	}
	if _, err := lean.WrapClosure(lean.Box(0)); err == nil {
		t.Fatal("WrapClosure(Box(0)) succeeded")
	}
	if _, err := lean.WrapClosure(lean.Box(lean.TagClosure)); err == nil {
		t.Fatal("WrapClosure(Box(TagClosure)) succeeded")
	}

	var nilClosure *lean.Closure
	if nilClosure.Arity() != 0 || nilClosure.NumFixed() != 0 {
		t.Fatalf("nil Closure metadata = (%d, %d)", nilClosure.Arity(), nilClosure.NumFixed())
	}
	if err := nilClosure.Close(); err != nil {
		t.Fatalf("nil Closure Close = %v", err)
	}
	if _, err := nilClosure.Call(lean.Box(1)); !errors.Is(err, lean.ErrClosureClosed) {
		t.Fatalf("nil Closure Call = %v, want ErrClosureClosed", err)
	}

	dummy := func(args ...lean.Object) (lean.Object, error) { return lean.Box(0), nil }
	if _, err := lean.NewCallback(nil, 1); err == nil {
		t.Fatal("NewCallback(nil, 1) succeeded")
	}
	for _, arity := range []int{-1, 0, 9, 100} {
		if _, err := lean.NewCallback(dummy, arity); err == nil {
			t.Fatalf("NewCallback arity %d succeeded", arity)
		}
		if _, err := lean.NewExceptCallback(dummy, arity); err == nil {
			t.Fatalf("NewExceptCallback arity %d succeeded", arity)
		}
	}
	if _, err := lean.NewIOCallback(nil, 0); err == nil {
		t.Fatal("NewIOCallback(nil, 0) succeeded")
	}
	for _, arity := range []int{-1, 8, 9} {
		if _, err := lean.NewIOCallback(dummy, arity); err == nil {
			t.Fatalf("NewIOCallback arity %d succeeded", arity)
		}
	}

	var nilCB *lean.Callback
	if _, err := nilCB.Closure(); !errors.Is(err, lean.ErrCallbackClosed) {
		t.Fatalf("nil Callback Closure = %v, want ErrCallbackClosed", err)
	}
	if err := nilCB.Err(); err != nil {
		t.Fatalf("nil Callback Err = %v", err)
	}
	if err := nilCB.Close(); err != nil {
		t.Fatalf("nil Callback Close = %v", err)
	}
}

func TestClosure(t *testing.T) {
	withCallbackRuntime(t, func(t *testing.T, f *callbackLibFuncs) {
		t.Run("InvalidHeapObjects", func(t *testing.T) {
			s := newString(t, "not a closure")
			defer lean.Dec(s)
			if _, err := lean.WrapClosure(s); err == nil {
				t.Fatal("WrapClosure(String) succeeded")
			}
			if got := lean.String(s); got != "not a closure" {
				t.Fatalf("WrapClosure failure altered string: %q", got)
			}

			ctor, err := liblean.AllocCtor(0, 1, 0)
			if err != nil {
				t.Fatal(err)
			}
			lean.Inc(s)
			liblean.CtorSet(ctor, 0, s)
			defer lean.Dec(ctor)
			if _, err := lean.WrapClosure(ctor); err == nil {
				t.Fatal("WrapClosure(Ctor) succeeded")
			}
		})

		t.Run("WrapAndCall", func(t *testing.T) {
			raw, err := lean.IOResult(f.makeAdder(lean.Box(10)))
			if err != nil {
				t.Fatal(err)
			}
			defer lean.Dec(raw)
			c, err := lean.WrapClosure(raw)
			if err != nil {
				t.Fatal(err)
			}
			defer c.Close()

			if c.Arity() != 2 || c.NumFixed() != 1 {
				t.Fatalf("adder Arity=%d NumFixed=%d, want (2, 1)", c.Arity(), c.NumFixed())
			}
			for _, x := range []uint64{0, 5, 32} {
				res, err := c.Call(lean.Box(x))
				if err != nil {
					t.Fatal(err)
				}
				if got := lean.Unbox(res); got != 10+x {
					t.Fatalf("adder(%d) = %d, want %d", x, got, 10+x)
				}
			}

			linRaw, err := lean.IOResult(f.makeLinear(lean.Box(3), lean.Box(5)))
			if err != nil {
				t.Fatal(err)
			}
			defer lean.Dec(linRaw)
			lin, err := lean.WrapClosure(linRaw)
			if err != nil {
				t.Fatal(err)
			}
			defer lin.Close()
			if lin.Arity() != 3 || lin.NumFixed() != 2 {
				t.Fatalf("linear Arity=%d NumFixed=%d, want (3, 2)", lin.Arity(), lin.NumFixed())
			}
			res, err := lin.Call(lean.Box(7))
			if err != nil {
				t.Fatal(err)
			}
			if got := lean.Unbox(res); got != 26 {
				t.Fatalf("linear(7) = %d, want 26", got)
			}
		})

		t.Run("MultiArgAndPartial", func(t *testing.T) {
			raw, err := lean.IOResult(f.makeJoin(0))
			if err != nil {
				t.Fatal(err)
			}
			defer lean.Dec(raw)
			c, err := lean.WrapClosure(raw)
			if err != nil {
				t.Fatal(err)
			}
			defer c.Close()

			res, err := c.Call(newString(t, "left"), newString(t, "right"))
			if err != nil {
				t.Fatal(err)
			}
			if got := lean.String(res); got != "left:right" {
				lean.Dec(res)
				t.Fatalf("join = %q, want left:right", got)
			}
			lean.Dec(res)

			// Partial application of 1 arg returns another Lean closure.
			partObj, err := c.Call(newString(t, "head"))
			if err != nil {
				t.Fatal(err)
			}
			defer lean.Dec(partObj)
			part, err := lean.WrapClosure(partObj)
			if err != nil {
				t.Fatal(err)
			}
			defer part.Close()
			res2, err := part.Call(newString(t, "tail"))
			if err != nil {
				t.Fatal(err)
			}
			if got := lean.String(res2); got != "head:tail" {
				lean.Dec(res2)
				t.Fatalf("partial join = %q, want head:tail", got)
			}
			lean.Dec(res2)
		})

		t.Run("ApplyN_Over16Args", func(t *testing.T) {
			raw, err := lean.IOResult(f.makeSum20(0))
			if err != nil {
				t.Fatal(err)
			}
			defer lean.Dec(raw)
			c, err := lean.WrapClosure(raw)
			if err != nil {
				t.Fatal(err)
			}
			defer c.Close()
			if c.Arity() != 20 || c.NumFixed() != 0 {
				t.Fatalf("sum20 Arity=%d NumFixed=%d, want (20, 0)", c.Arity(), c.NumFixed())
			}

			args := make([]lean.Object, 20)
			for i := range args {
				args[i] = lean.Box(uint64(i + 1))
			}
			res, err := c.Call(args...)
			if err != nil {
				t.Fatal(err)
			}
			if got := lean.Unbox(res); got != 210 {
				t.Fatalf("sum20 = %d, want 210", got)
			}

			// Partial ApplyN with 17 args, then Apply3 for the final 3.
			partObj, err := c.Call(args[:17]...)
			if err != nil {
				t.Fatal(err)
			}
			defer lean.Dec(partObj)
			part, err := lean.WrapClosure(partObj)
			if err != nil {
				t.Fatal(err)
			}
			defer part.Close()
			res2, err := part.Call(args[17:]...)
			if err != nil {
				t.Fatal(err)
			}
			if got := lean.Unbox(res2); got != 210 {
				t.Fatalf("partial sum20 = %d, want 210", got)
			}
		})

		t.Run("PreCallErrorsKeepArgOwnership", func(t *testing.T) {
			raw, err := lean.IOResult(f.makeJoin(0))
			if err != nil {
				t.Fatal(err)
			}
			defer lean.Dec(raw)
			c, err := lean.WrapClosure(raw)
			if err != nil {
				t.Fatal(err)
			}

			if _, err := c.Call(); err == nil {
				t.Fatal("Call() with 0 args succeeded")
			}

			kept := newString(t, "preserved")
			defer lean.Dec(kept)
			if _, err := c.Call(kept, 0); err == nil {
				t.Fatal("Call with nil arg succeeded")
			}
			if got := lean.String(kept); got != "preserved" {
				t.Fatalf("kept string corrupted after nil-arg error: %q", got)
			}

			if err := c.Close(); err != nil {
				t.Fatal(err)
			}
			if err := c.Close(); err != nil {
				t.Fatalf("second Close = %v", err)
			}
			if _, err := c.Call(kept); !errors.Is(err, lean.ErrClosureClosed) {
				t.Fatalf("Call after Close = %v, want ErrClosureClosed", err)
			}
			if got := lean.String(kept); got != "preserved" {
				t.Fatalf("kept string corrupted after closed error: %q", got)
			}
		})

		t.Run("ConcurrentCallsAndClose", func(t *testing.T) {
			raw, err := lean.IOResult(f.makeAdder(lean.Box(100)))
			if err != nil {
				t.Fatal(err)
			}
			defer lean.Dec(raw)
			c, err := lean.WrapClosure(raw)
			if err != nil {
				t.Fatal(err)
			}

			var wg sync.WaitGroup
			for g := range 8 {
				wg.Go(func() {
					for i := range 200 {
						x := uint64(g*200 + i)
						res, err := c.Call(lean.Box(x))
						if errors.Is(err, lean.ErrClosureClosed) {
							return
						}
						if err != nil {
							t.Errorf("Call(%d): %v", x, err)
							return
						}
						if got := lean.Unbox(res); got != 100+x {
							t.Errorf("adder(%d) = %d", x, got)
							return
						}
					}
				})
			}
			if err := c.Close(); err != nil {
				t.Fatal(err)
			}
			wg.Wait()

			if _, err := c.Call(lean.Box(1)); !errors.Is(err, lean.ErrClosureClosed) {
				t.Fatalf("Call after Close = %v, want ErrClosureClosed", err)
			}
			_ = strconv.Itoa(1) // keep strconv available if needed
		})
	})
}
