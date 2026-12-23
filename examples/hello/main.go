// Command hello builds a small Lean module and calls it from Go without cgo.
package main

import (
	"context"
	_ "embed"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"time"

	"github.com/tmc/golean/liblean"
	"github.com/tmc/golean/toolchain"
)

//go:embed Hello.lean
var source []byte

func main() {
	ctx, cancel := context.WithTimeout(context.Background(), 2*time.Minute)
	defer cancel()
	if err := run(ctx); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func run(ctx context.Context) error {
	b, err := build(ctx)
	if err != nil {
		return err
	}
	msg, err := b.Greet("Go")
	if err != nil {
		return err
	}
	sum, err := b.Add(19, 23)
	if err != nil {
		return err
	}
	fmt.Printf("%s Lean computed 19 + 23 = %d.\n", msg, sum)
	return nil
}

func build(ctx context.Context) (*Bindings, error) {
	tc, err := toolchain.Open(ctx, liblean.HeaderRelease)
	if err != nil {
		return nil, fmt.Errorf("install leanprover/lean4:%s with elan: %w", liblean.HeaderRelease, err)
	}
	dir, err := os.MkdirTemp("", "golean-hello-")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(dir)
	if err := os.WriteFile(filepath.Join(dir, "Hello.lean"), source, 0600); err != nil {
		return nil, err
	}
	lib := filepath.Join(dir, "libhello.so")
	if runtime.GOOS == "darwin" {
		lib = filepath.Join(dir, "libhello.dylib")
	}
	libdir := filepath.Dir(tc.RuntimePath())
	for _, args := range [][]string{
		{"lean", "-c", "Hello.c", "Hello.lean"},
		{"leanc", "-DLEAN_EXPORTING", "-fPIC", "-shared", "-o", lib, "Hello.c", "-L" + libdir, "-lleanshared", "-Wl,-rpath," + libdir},
	} {
		cmd := tc.Command(ctx, args[0], args[1:]...)
		cmd.Dir = dir
		if out, err := cmd.CombinedOutput(); err != nil {
			return nil, fmt.Errorf("%s: %w\n%s", args[0], err, out)
		}
	}
	return Open(ctx, lib)
}
