// Command native builds a Lean module and demonstrates v0.4 native conversions,
// library/signature verification, and isolated calls without cgo.
package main

import (
	"context"
	_ "embed"
	"errors"
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"runtime"
	"time"

	"github.com/tmc/golean"
	"github.com/tmc/golean/liblean"
	"github.com/tmc/golean/toolchain"
)

//go:embed Native.lean
var nativeSource []byte

//go:embed lakefile.toml
var lakefileSource []byte

//go:embed lean-toolchain
var toolchainSource []byte

func main() {
	if ServeIsolatedIfRequested() {
		return
	}
	ctx, cancel := context.WithTimeout(context.Background(), 3*time.Minute)
	defer cancel()
	if err := run(ctx); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func run(ctx context.Context) error {
	dir, lib, err := buildProject(ctx, nativeSource)
	if err != nil {
		return err
	}
	defer os.RemoveAll(dir)

	// 1. Verify library signatures, symbols, and freshness before initializing Lean.
	b, err := OpenVerified(ctx, lib, dir)
	if err != nil {
		return err
	}

	// 2. Demonstrate v0.4 native conversions: Nat, Int, Float, nested structs,
	// enums, recursive inductives, List (Prod ...), IO, and typed Except.
	expr := ExprAdd{
		Lhs: ExprLit{Val: big.NewInt(1_000_000_000_000_000_000)},
		Rhs: ExprLit{Val: big.NewInt(-42)},
	}
	val, err := b.EvalExpr(expr)
	if err != nil {
		return err
	}
	scaled, err := b.ScaleNat(new(big.Int).Lsh(big.NewInt(1), 80), 3)
	if err != nil {
		return err
	}
	env, err := b.BumpEnvelope(Envelope{
		Header:   Header{Version: 1, Tag: "telemetry"},
		Seq:      9,
		Weight:   1.25,
		Urgent:   false,
		Priority: PriorityNormal,
	})
	if err != nil {
		return err
	}
	summary, err := b.SummarizeIO([]Prod_String_UInt64{{Fst: "cpu", Snd: 10}, {Fst: "mem", Snd: 32}})
	if err != nil {
		return err
	}
	if _, err := b.SafeLookup([]uint64{10, 20}, big.NewInt(5)); err == nil {
		return errors.New("expected Except error for out-of-bounds lookup")
	} else {
		var ee *ExceptError[uint64]
		if !errors.As(err, &ee) {
			return fmt.Errorf("expected *ExceptError[uint64], got %T: %w", err, err)
		}
		fmt.Printf("eval=%s scaled_bits=%d env=%+v summary=%q except_idx=%d\n",
			val, scaled.BitLen(), env, summary, ee.Value)
	}

	// 3. Demonstrate stale library detection and signature mismatch rejection.
	future := time.Now().Add(time.Minute)
	olean := filepath.Join(dir, ".lake", "build", "lib", "lean", "Native.olean")
	if err := os.Chtimes(olean, future, future); err != nil {
		return err
	}
	if err := VerifyLibrary(ctx, lib, dir); !errors.Is(err, ErrStaleLibrary) {
		return fmt.Errorf("expected ErrStaleLibrary, got %v", err)
	}
	fmt.Println("stale check: rejected with ErrStaleLibrary")

	mismatchSrc := []byte("namespace Native\n@[export native_scale_nat] def scaleNat (n : Nat) : Nat := n\nend Native\n")
	mDir, mLib, err := buildProject(ctx, mismatchSrc)
	if err != nil {
		return err
	}
	defer os.RemoveAll(mDir)
	if err := VerifyLibrary(ctx, mLib, mDir); !errors.Is(err, ErrSignatureMismatch) {
		return fmt.Errorf("expected ErrSignatureMismatch, got %v", err)
	}
	fmt.Println("mismatch check: rejected with ErrSignatureMismatch")

	// 4. Demonstrate isolated calls: panic detection (LEAN_ABORT_ON_PANIC=1)
	// and context cancellation killing the child process group.
	iso, err := OpenIsolated(ctx, lib)
	if err != nil {
		return err
	}
	defer iso.Close()

	if _, err := iso.UnsafeLookup(ctx, []uint64{10}, big.NewInt(9)); err == nil {
		return errors.New("expected IsolatedCallError on Lean panic")
	} else {
		var ice *lean.IsolatedCallError
		if !errors.As(err, &ice) {
			return fmt.Errorf("expected *lean.IsolatedCallError, got %T: %w", err, err)
		}
		fmt.Printf("isolated panic detected: symbol=%s exit=%d\n", ice.Symbol, ice.ExitCode)
	}

	iso2, err := OpenIsolated(ctx, lib)
	if err != nil {
		return err
	}
	defer iso2.Close()
	cctx, cancel := context.WithTimeout(ctx, 50*time.Millisecond)
	defer cancel()
	if _, err := iso2.Spin(cctx, 50_000_000_000); !errors.Is(err, context.DeadlineExceeded) {
		return fmt.Errorf("expected context.DeadlineExceeded, got %v", err)
	}
	fmt.Println("isolated cancel: worker killed on deadline")
	return nil
}

func buildProject(ctx context.Context, src []byte) (dir, lib string, err error) {
	dir, err = os.MkdirTemp("", "golean-native-")
	if err != nil {
		return "", "", err
	}
	cleanup := true
	defer func() {
		if cleanup {
			os.RemoveAll(dir)
		}
	}()
	for name, data := range map[string][]byte{
		"lean-toolchain": toolchainSource,
		"lakefile.toml":  lakefileSource,
		"Native.lean":    src,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), data, 0600); err != nil {
			return "", "", err
		}
	}
	tc, err := toolchain.Project(ctx, dir)
	if err != nil {
		return "", "", fmt.Errorf("install leanprover/lean4:%s with elan: %w", liblean.HeaderRelease, err)
	}
	lib = filepath.Join(dir, "libnative.so")
	if runtime.GOOS == "darwin" {
		lib = filepath.Join(dir, "libnative.dylib")
	}
	libdir := filepath.Dir(tc.RuntimePath())
	for _, args := range [][]string{
		{"lake", "build", "Native"},
		{"lean", "-c", "Native.c", "Native.lean"},
		{"leanc", "-DLEAN_EXPORTING", "-fPIC", "-shared", "-o", lib, "Native.c", "-L" + libdir, "-lleanshared", "-Wl,-rpath," + libdir},
	} {
		cmd := tc.Command(ctx, args[0], args[1:]...)
		cmd.Dir = dir
		if out, err := cmd.CombinedOutput(); err != nil {
			return "", "", fmt.Errorf("%s: %w\n%s", args[0], err, out)
		}
	}
	cleanup = false
	return dir, lib, nil
}
