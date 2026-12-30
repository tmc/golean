//go:build darwin || linux

package leanprobe

import (
	"context"
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/tmc/golean/toolchain"
)

func testCacheDir(t *testing.T) string {
	t.Helper()
	base, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	dir := filepath.Join(base, "probe-cache")
	t.Setenv("GOLEAN_QUERY_CACHE", dir)
	return dir
}

func makeFakeToolchain(t *testing.T, rev string) (toolchain.Toolchain, string) {
	t.Helper()
	root, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	bin := filepath.Join(root, "bin")
	if err := os.Mkdir(bin, 0700); err != nil {
		t.Fatal(err)
	}
	tc := toolchain.Toolchain{
		Root: root,
		Profile: toolchain.Profile{
			Release:  "v4.99.2",
			Revision: rev,
			Platform: "test-arch",
		},
	}
	return tc, filepath.Join(bin, "lean")
}

func writeFakeLean(t *testing.T, leanPath, body string) {
	t.Helper()
	script := "#!/bin/sh\ntest \"$1\" = --stdin && test \"$LEAN_ABORT_ON_PANIC\" = 1 || exit 2\n" + body + "\n"
	if err := os.WriteFile(leanPath, []byte(script), 0700); err != nil {
		t.Fatal(err)
	}
}

const successBody = `sed -n 's/^#eval IO.println "\(.*\)"$/\1/p'`

func TestRequire(t *testing.T) {
	testCacheDir(t)
	tc, leanPath := makeFakeToolchain(t, strings.Repeat("a", 40))
	ctx := t.Context()
	src := []byte("import Lean")

	// Failures must never be cached.
	writeFakeLean(t, leanPath, "cat")
	if err := Require(ctx, tc, "test", src); err == nil || !strings.Contains(err.Error(), "missing completion marker") {
		t.Fatalf("echoed source: %v", err)
	}
	writeFakeLean(t, leanPath, successBody+"; echo 'incompatible' >&2; exit 1")
	if err := Require(ctx, tc, "test", src); err == nil || !strings.Contains(err.Error(), "incompatible") {
		t.Fatalf("marker on failure: %v", err)
	}

	// Count invocations and toggle failures via external files without modifying leanPath.
	stateDir := t.TempDir()
	countFile := filepath.Join(stateDir, "calls")
	failFlag := filepath.Join(stateDir, "fail")
	writeFakeLean(t, leanPath, "printf x >> "+countFile+"\ntest ! -e "+failFlag+" || exit 1\n"+successBody)

	if err := Require(ctx, tc, "test", src); err != nil {
		t.Fatal(err)
	}
	if err := Require(ctx, tc, "test", src); err != nil {
		t.Fatalf("in-process reuse failed: %v", err)
	}
	gotCount, err := os.ReadFile(countFile)
	if err != nil || string(gotCount) != "x" {
		t.Fatalf("expected 1 probe invocation on in-process reuse, got %q (%v)", gotCount, err)
	}

	// Pre-canceled context returns cancellation even on cached probe.
	canceled, cancel := context.WithCancel(ctx)
	cancel()
	if err := Require(canceled, tc, "test", src); !errors.Is(err, context.Canceled) {
		t.Fatalf("canceled: %v", err)
	}

	// Toggle external failure flag: original key still hits cache, while any
	// dimension mismatch (script, revision, root path, or GOLEAN_QUERY_CACHE=off)
	// misses and executes leanPath.
	if err := os.WriteFile(failFlag, []byte("1"), 0600); err != nil {
		t.Fatal(err)
	}
	if err := Require(ctx, tc, "test", src); err != nil {
		t.Fatalf("cached entry unexpectedly missed: %v", err)
	}
	if err := Require(ctx, tc, "test", []byte("import Init")); err == nil {
		t.Fatal("reused probe for another worker script")
	}
	changed := tc
	changed.Profile.Revision = strings.Repeat("b", 40)
	if err := Require(ctx, changed, "test", src); err == nil {
		t.Fatal("reused probe for another revision")
	}
	otherPath, otherLean := makeFakeToolchain(t, tc.Profile.Revision)
	writeFakeLean(t, otherLean, "exit 1")
	if err := Require(ctx, otherPath, "test", src); err == nil {
		t.Fatal("reused probe across different root path")
	}
	t.Run("opt_out", func(t *testing.T) {
		t.Setenv("GOLEAN_QUERY_CACHE", "off")
		if err := Require(ctx, tc, "test", src); err == nil {
			t.Fatal("reused disabled cache")
		}
	})

	// Replacing the lean executable itself must invalidate both in-memory and disk cache.
	_ = os.Remove(failFlag)
	writeFakeLean(t, leanPath, "exit 1")
	if err := Require(ctx, tc, "test", src); err == nil {
		t.Fatal("reused cache after lean executable replacement")
	}
}

func TestRequireKnownPinBypassesProbeAndCache(t *testing.T) {
	cacheDir := testCacheDir(t)
	tc := toolchain.Toolchain{
		Root: t.TempDir(),
		Profile: toolchain.Profile{
			Release:  "v4.37.1",
			Revision: "6be762c4573d467cf3159beda61a8e74cc269a36",
		},
	}
	if !tc.ReviewedRevision() {
		t.Fatal("expected v4.37.1 fixture to have ReviewedRevision() == true")
	}
	if err := Require(t.Context(), tc, "test", []byte("import Lean")); err != nil {
		t.Fatalf("known pin failed: %v", err)
	}
	if _, err := os.Stat(cacheDir); !os.IsNotExist(err) {
		t.Fatalf("known pin created disk cache dir %s: %v", cacheDir, err)
	}
}

func TestRequireCrossProcessHelper(t *testing.T) {
	if os.Getenv("GOLEAN_LEANPROBE_HELPER") != "1" {
		return
	}
	root := os.Getenv("GOLEAN_LEANPROBE_ROOT")
	rev := os.Getenv("GOLEAN_LEANPROBE_REV")
	src := []byte(os.Getenv("GOLEAN_LEANPROBE_SRC"))
	tc := toolchain.Toolchain{
		Root:    root,
		Profile: toolchain.Profile{Release: "v4.99.2", Revision: rev, Platform: "test-arch"},
	}
	if err := Require(context.Background(), tc, "helper", src); err != nil {
		t.Fatal(err)
	}
}

func TestRequireCrossProcess(t *testing.T) {
	cacheDir := testCacheDir(t)
	tc, leanPath := makeFakeToolchain(t, strings.Repeat("c", 40))
	countFile := filepath.Join(t.TempDir(), "calls")
	writeFakeLean(t, leanPath, "printf x >> "+countFile+"\n"+successBody)
	src := "import Lean\n-- cross-process"

	runChild := func(cacheEnv string, wantFail bool) {
		t.Helper()
		cmd := exec.CommandContext(t.Context(), os.Args[0], "-test.run=^TestRequireCrossProcessHelper$")
		cmd.Env = append(os.Environ(),
			"GOLEAN_LEANPROBE_HELPER=1",
			"GOLEAN_LEANPROBE_ROOT="+tc.Root,
			"GOLEAN_LEANPROBE_REV="+tc.Profile.Revision,
			"GOLEAN_LEANPROBE_SRC="+src,
			"GOLEAN_QUERY_CACHE="+cacheEnv,
		)
		out, err := cmd.CombinedOutput()
		if wantFail {
			if err == nil {
				t.Fatalf("child unexpectedly succeeded:\n%s", out)
			}
			return
		}
		if err != nil {
			t.Fatalf("child failed: %v\n%s", err, out)
		}
	}

	// Process 1: cold cache executes lean once and populates disk cache.
	runChild(cacheDir, false)
	// Process 2: separate OS process reuses disk cache without executing lean.
	runChild(cacheDir, false)
	if b, err := os.ReadFile(countFile); err != nil || string(b) != "x" {
		t.Fatalf("expected 1 lean execution across 2 processes, got %q (%v)", b, err)
	}

	// Process 3: GOLEAN_QUERY_CACHE=off bypasses disk cache and runs lean again.
	runChild("off", false)
	if b, err := os.ReadFile(countFile); err != nil || string(b) != "xx" {
		t.Fatalf("expected 2nd lean execution with GOLEAN_QUERY_CACHE=off, got %q (%v)", b, err)
	}

	// Process 4: replacing the lean binary invalidates the cross-process cache.
	writeFakeLean(t, leanPath, "exit 1")
	runChild(cacheDir, true)
}

func TestRequireCorruptAndPermissions(t *testing.T) {
	ctx := t.Context()
	src := []byte("import Lean\n-- corrupt-perms")

	t.Run("corrupt_and_tampered_entries_fail_open", func(t *testing.T) {
		cacheDir := testCacheDir(t)
		tc, leanPath := makeFakeToolchain(t, strings.Repeat("d", 40))
		countFile := filepath.Join(t.TempDir(), "calls")
		writeFakeLean(t, leanPath, "printf x >> "+countFile+"\n"+successBody)

		if err := Require(ctx, tc, "test", src); err != nil {
			t.Fatal(err)
		}
		meta, ok := buildProbeKey(tc, src)
		if !ok {
			t.Fatal("buildProbeKey failed")
		}
		entry := entryPath(cacheDir, meta)

		// Corrupt JSON: clear in-memory passed so disk path is exercised.
		passed.Clear()
		if err := os.WriteFile(entry, []byte("{corrupt"), 0600); err != nil {
			t.Fatal(err)
		}
		if err := Require(ctx, tc, "test", src); err != nil {
			t.Fatalf("corrupt cache did not fail open: %v", err)
		}

		// Tampered protocol field in JSON must be rejected and refreshed.
		passed.Clear()
		tampered := meta
		tampered.Protocol = "leanprobe/v0:other"
		b, _ := json.Marshal(tampered)
		if err := os.WriteFile(entry, b, 0600); err != nil {
			t.Fatal(err)
		}
		if err := Require(ctx, tc, "test", src); err != nil {
			t.Fatalf("tampered protocol did not fail open: %v", err)
		}

		// Permissive mode 0644 on entry must be rejected and refreshed.
		passed.Clear()
		if err := os.Chmod(entry, 0644); err != nil {
			t.Fatal(err)
		}
		if err := Require(ctx, tc, "test", src); err != nil {
			t.Fatalf("0644 entry did not fail open: %v", err)
		}

		// Symlink entry must be rejected and replaced cleanly.
		passed.Clear()
		if err := os.Remove(entry); err != nil {
			t.Fatal(err)
		}
		target := filepath.Join(t.TempDir(), "elsewhere")
		_ = os.WriteFile(target, []byte("{}"), 0600)
		if err := os.Symlink(target, entry); err != nil {
			t.Fatal(err)
		}
		if err := Require(ctx, tc, "test", src); err != nil {
			t.Fatalf("symlink entry did not fail open: %v", err)
		}

		if got, _ := os.ReadFile(countFile); len(got) != 5 {
			t.Fatalf("expected 5 probes (1 initial + 4 invalidations), got %d (%q)", len(got), got)
		}
	})

	t.Run("unusable_cache_dirs_fail_open", func(t *testing.T) {
		tc, leanPath := makeFakeToolchain(t, strings.Repeat("e", 40))
		writeFakeLean(t, leanPath, successBody)

		// Relative path fails open.
		passed.Clear()
		t.Setenv("GOLEAN_QUERY_CACHE", "relative/cache")
		if err := Require(ctx, tc, "test", src); err != nil {
			t.Fatalf("relative cache dir failed instead of failing open: %v", err)
		}

		// Public 0755 directory fails open.
		base, _ := filepath.EvalSymlinks(t.TempDir())
		pubDir := filepath.Join(base, "pub")
		if err := os.Mkdir(pubDir, 0755); err != nil {
			t.Fatal(err)
		}
		passed.Clear()
		t.Setenv("GOLEAN_QUERY_CACHE", pubDir)
		if err := Require(ctx, tc, "test", src); err != nil {
			t.Fatalf("0755 cache dir failed instead of failing open: %v", err)
		}

		// Read-only 0500 directory fails open.
		roDir := filepath.Join(base, "ro")
		if err := os.Mkdir(roDir, 0500); err != nil {
			t.Fatal(err)
		}
		t.Cleanup(func() { _ = os.Chmod(roDir, 0700) })
		passed.Clear()
		t.Setenv("GOLEAN_QUERY_CACHE", roDir)
		if err := Require(ctx, tc, "test", src); err != nil {
			t.Fatalf("0500 cache dir failed instead of failing open: %v", err)
		}

		// Symlink cache directory fails open.
		privDir := filepath.Join(base, "priv")
		if err := os.Mkdir(privDir, 0700); err != nil {
			t.Fatal(err)
		}
		linkDir := filepath.Join(base, "link")
		if err := os.Symlink(privDir, linkDir); err != nil {
			t.Fatal(err)
		}
		passed.Clear()
		t.Setenv("GOLEAN_QUERY_CACHE", linkDir)
		if err := Require(ctx, tc, "test", src); err != nil {
			t.Fatalf("symlink cache dir failed instead of failing open: %v", err)
		}
	})
}

func TestRequireConcurrencyAndLockCancel(t *testing.T) {
	cacheDir := testCacheDir(t)
	tc, leanPath := makeFakeToolchain(t, strings.Repeat("f", 40))
	countFile := filepath.Join(t.TempDir(), "calls")
	writeFakeLean(t, leanPath, "printf x >> "+countFile+"\n"+successBody)
	src := []byte("import Lean\n-- concurrent")

	// Cold cache + concurrent callers: directory flock ensures one probe runs.
	var wg sync.WaitGroup
	var failed atomic.Bool
	for range 8 {
		wg.Go(func() {
			if err := Require(t.Context(), tc, "test", src); err != nil {
				t.Errorf("concurrent Require: %v", err)
				failed.Store(true)
			}
		})
	}
	wg.Wait()
	if failed.Load() {
		t.FailNow()
	}
	if b, err := os.ReadFile(countFile); err != nil || string(b) != "x" {
		t.Fatalf("expected 1 probe under concurrency, got %q (%v)", b, err)
	}

	// Cancel while lockDir is held by another caller.
	passed.Clear()
	lock, err := lockDir(t.Context(), cacheDir)
	if err != nil {
		t.Fatal(err)
	}
	defer lock.Close()

	waitCtx, cancel := context.WithTimeout(t.Context(), 100*time.Millisecond)
	defer cancel()
	if err := Require(waitCtx, tc, "test", []byte("import Lean\n-- locked")); !errors.Is(err, context.DeadlineExceeded) {
		t.Fatalf("locked cancel = %v, want DeadlineExceeded", err)
	}
}
