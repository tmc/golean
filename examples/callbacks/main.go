// Command callbacks demonstrates bidirectional closures and callbacks between Go and Lean without cgo.
package main

import (
	"context"
	_ "embed"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"sync"
	"time"

	"github.com/tmc/golean"
	"github.com/tmc/golean/liblean"
	"github.com/tmc/golean/toolchain"
)

//go:embed Callbacks.lean
var source []byte

var (
	initOnce       sync.Once
	initErr        error
	makeMultiplier func(lean.Object) lean.Object
	mapNats        func(lean.Object, lean.Object) lean.Object
	runEffect      func(lean.Object, lean.Object) lean.Object
)

func main() {
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()
	if err := run(ctx); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func run(ctx context.Context) error {
	if err := ensureInit(ctx); err != nil {
		return err
	}

	// 1. Call a Lean closure from Go using lean.WrapClosure.
	rawClosure, err := lean.IOResult(makeMultiplier(lean.Box(6)))
	if err != nil {
		return err
	}
	defer lean.Dec(rawClosure)

	mult, err := lean.WrapClosure(rawClosure)
	if err != nil {
		return err
	}
	defer mult.Close()

	prod, err := mult.Call(lean.Box(7))
	if err != nil {
		return err
	}
	fmt.Printf("lean closure: arity=%d fixed=%d 6*7=%d\n", mult.Arity(), mult.NumFixed(), lean.Unbox(prod))

	// 2. Pass a pure Go callback to Lean's List.map.
	cb, err := lean.NewCallback(func(args ...lean.Object) (lean.Object, error) {
		return lean.Box(lean.Unbox(args[0])*10 + 1), nil
	}, 1)
	if err != nil {
		return err
	}
	defer cb.Close()

	cbObj, err := cb.Closure()
	if err != nil {
		return err
	}
	xs, err := buildNatList([]uint64{1, 2, 3, 4})
	if err != nil {
		lean.Dec(cbObj)
		return err
	}
	mapped := mapNats(cbObj, xs)
	defer lean.Dec(mapped)
	fmt.Printf("go callback in List.map: %v\n", readNatList(mapped))

	// 3. Pass an IO Go callback to Lean, demonstrating error propagation.
	ioCB, err := lean.NewIOCallback(func(args ...lean.Object) (lean.Object, error) {
		x := lean.Unbox(args[0])
		if x == 0 {
			return 0, errors.New("zero is disallowed")
		}
		return lean.Box(x + 100), nil
	}, 1)
	if err != nil {
		return err
	}
	defer ioCB.Close()

	for _, x := range []uint64{5, 0} {
		ioObj, err := ioCB.Closure()
		if err != nil {
			return err
		}
		msgObj, err := lean.IOResult(runEffect(ioObj, lean.Box(x)))
		if err != nil {
			return err
		}
		fmt.Printf("go IO callback(%d): %s\n", x, lean.String(msgObj))
		lean.Dec(msgObj)
	}
	return nil
}

func ensureInit(ctx context.Context) error {
	initOnce.Do(func() {
		tc, err := toolchain.Open(ctx, liblean.HeaderRelease)
		if err != nil {
			initErr = fmt.Errorf("install leanprover/lean4:%s with elan: %w", liblean.HeaderRelease, err)
			return
		}
		dir, err := os.MkdirTemp("", "golean-callbacks-")
		if err != nil {
			initErr = err
			return
		}
		defer os.RemoveAll(dir)
		if err := os.WriteFile(filepath.Join(dir, "Callbacks.lean"), source, 0600); err != nil {
			initErr = err
			return
		}
		lib := filepath.Join(dir, "libcallbacks.so")
		if runtime.GOOS == "darwin" {
			lib = filepath.Join(dir, "libcallbacks.dylib")
		}
		libdir := filepath.Dir(tc.RuntimePath())
		for _, args := range [][]string{
			{"lean", "-c", "Callbacks.c", "Callbacks.lean"},
			{"leanc", "-DLEAN_EXPORTING", "-fPIC", "-shared", "-o", lib, "Callbacks.c", "-L" + libdir, "-lleanshared", "-Wl,-rpath," + libdir},
		} {
			cmd := tc.Command(ctx, args[0], args[1:]...)
			cmd.Dir = dir
			if out, err := cmd.CombinedOutput(); err != nil {
				initErr = fmt.Errorf("%s: %w\n%s", args[0], err, out)
				return
			}
		}
		l, err := lean.Open(lib)
		if err != nil {
			initErr = err
			return
		}
		for _, spec := range []struct {
			fn   any
			name string
		}{
			{&makeMultiplier, "callbacks_make_multiplier"},
			{&mapNats, "callbacks_map_nats"},
			{&runEffect, "callbacks_run_effect"},
		} {
			if err := l.Func(spec.fn, spec.name); err != nil {
				initErr = err
				return
			}
		}
		initErr = lean.Initialize(lean.Module{Library: l, Name: "Callbacks"})
	})
	return initErr
}

func buildNatList(vals []uint64) (lean.Object, error) {
	list := lean.Box(0)
	for i := len(vals) - 1; i >= 0; i-- {
		node, err := liblean.AllocCtor(1, 2, 0)
		if err != nil {
			lean.Dec(list)
			return 0, err
		}
		liblean.CtorSet(node, 0, lean.Box(vals[i]))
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
