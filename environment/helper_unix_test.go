//go:build darwin || linux

package environment

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

func cacheTestDir(t *testing.T) string {
	t.Helper()
	base, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	path := filepath.Join(base, "cache")
	t.Setenv("GOLEAN_QUERY_CACHE", path)
	return path
}

func TestCompiledQueries(t *testing.T) {
	dir, tc, names := projectionFixture(t)
	ctx := t.Context()
	cache := cacheTestDir(t)
	start := time.Now()
	if _, err := cachedQuery(ctx, tc, t.TempDir()); err != nil {
		t.Fatal(err)
	}
	t.Log("cold build", time.Since(start))
	// An invalid executable would make the first query fail if it were run.
	key, _ := queryBuild(tc)
	if err := os.WriteFile(filepath.Join(cache, key, "query"), []byte("invalid"), 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := cachedQuery(ctx, tc, t.TempDir()); err != nil {
		t.Fatalf("rebuild: %v", err)
	}
	requests := []serveRequest{
		{Op: "list"},
		{Op: "lookup", Names: []string{"use5"}},
		{Op: "summary", Names: names},
		{Op: "inspect", Names: names, IncludeTypeExpr: true},
	}
	want := map[string][]byte{}
	for _, setting := range []string{"off", cache} {
		t.Setenv("GOLEAN_QUERY_CACHE", setting)
		args, err := queryArgs(ctx, tc, t.TempDir())
		if err != nil {
			t.Fatal(err)
		}
		if (len(args) == 2) != (setting == cache) {
			t.Fatalf("wrong implementation %q", args)
		}
		s, err := OpenSession(ctx, tc, dir)
		if err != nil {
			t.Fatal(err)
		}
		defer s.Close()
		if (filepath.Base(s.cmd.Args[2]) == "query") != (setting == cache) {
			t.Fatalf("wrong session %q", s.cmd.Args)
		}
		for _, req := range requests {
			req.Module = "Fix"
			start := time.Now()
			cmd := lake.Command(ctx, tc, dir, slices.Concat(args, []string{"Fix", req.Op}, req.Names)...)
			cmd.Stdin = strings.NewReader("nonce\n")
			data, err := cmd.CombinedOutput()
			if err != nil {
				t.Fatalf("%s: %v: %s", req.Op, err, data)
			}
			t.Log(req.Op, filepath.Base(args[1]), time.Since(start))
			var raw json.RawMessage
			if err := decode(data, "nonce", &raw); err != nil {
				t.Fatal(err)
			}
			if setting == "off" {
				want[req.Op] = data
			} else if !bytes.Equal(want[req.Op], data) {
				t.Errorf("compiled %s differs from script", req.Op)
			}
			if req.Op == "summary" || req.Op == "inspect" {
				var rows []Summary
				if err := json.Unmarshal(raw, &rows); err != nil || len(rows) != 24 {
					t.Fatalf("%s: %v, %d rows", req.Op, err, len(rows))
				}
				for i, r := range rows {
					if r.Name != names[i] || !slices.Equal(r.Axioms, []string{"sorryAx"}) {
						t.Errorf("%s: %v", r.Name, r.Axioms)
					}
				}
			}
			var got json.RawMessage
			if err := s.exchange(ctx, req, &got); err != nil {
				t.Fatal(err)
			}
			if !bytes.Equal(got, raw) {
				t.Errorf("session %s differs from one-shot", req.Op)
			}
		}
		s.Close()
	}
}

func TestCachePublication(t *testing.T) {
	cacheTestDir(t)
	dir, err := cacheDir()
	if err != nil {
		t.Fatal(err)
	}
	var count atomic.Int32
	build := func(stage string) error {
		count.Add(1)
		path := filepath.Join(stage, "query")
		if err := os.WriteFile(path, []byte("verified"), 0600); err != nil {
			return err
		}
		return os.Chmod(path, 0775)
	}
	ctx := t.Context()
	var wg sync.WaitGroup
	for range 6 {
		tmp := t.TempDir()
		wg.Go(func() {
			path, err := installQuery(ctx, dir, "key", tmp, build)
			if err != nil {
				t.Error(err)
				return
			}
			data, err := os.ReadFile(path)
			if err != nil || string(data) != "verified" {
				t.Errorf("copy %q: %v", data, err)
			}
		})
	}
	wg.Wait()
	if count.Load() != 1 {
		t.Fatalf("got %d builds on first use", count.Load())
	}
	entry := filepath.Join(dir, "key")
	exe := filepath.Join(entry, "query")
	if err := os.WriteFile(exe, []byte("modified"), 0600); err != nil {
		t.Fatal(err)
	}
	path, err := installQuery(ctx, dir, "key", t.TempDir(), build)
	if err != nil {
		t.Fatal(err)
	}
	if count.Load() != 2 {
		t.Fatal("did not rebuild after tampering")
	}
	if err := os.WriteFile(exe, []byte("changed after verification"), 0600); err != nil {
		t.Fatal(err)
	}
	if b, err := os.ReadFile(path); err != nil || string(b) != "verified" {
		t.Fatalf("executing unverified bytes %q: %v", b, err)
	}
	if err := os.Remove(exe); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(path, exe); err != nil {
		t.Fatal(err)
	}
	if _, err := verifiedQuery(entry); err == nil {
		t.Error("accepted symlink to valid binary")
	}
	if _, err := installQuery(ctx, dir, "key", t.TempDir(), func(string) error { return os.ErrInvalid }); err == nil {
		t.Fatal("accepted failed build")
	}
	if _, err := os.Stat(entry); !os.IsNotExist(err) {
		t.Fatal("failed build published")
	}
}

func TestPrivateCache(t *testing.T) {
	dir := cacheTestDir(t)
	if err := os.Mkdir(dir, 0700); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(dir, 0755); err != nil {
		t.Fatal(err)
	}
	if _, err := cacheDir(); err == nil {
		t.Fatal("accepted public directory")
	}
	link := dir + "-link"
	if err := os.Symlink(dir, link); err != nil {
		t.Fatal(err)
	}
	if err := os.Chmod(dir, 0700); err != nil {
		t.Fatal(err)
	}
	for _, bad := range []string{link, filepath.Join(link, "subdir")} {
		t.Setenv("GOLEAN_QUERY_CACHE", bad)
		if _, err := cacheDir(); err == nil {
			t.Fatalf("accepted symlink %s", bad)
		}
	}
}

// Keep the cache tests independent of the worker compatibility probe.
func cacheToolchain(root string) toolchain.Toolchain {
	return toolchain.Toolchain{Root: root, Profile: toolchain.Profile{
		Release: "v4.34.0", Revision: "293d5d0c0c3f3dded4688b3ccd6a33939ac5102b",
	}}
}

func TestQueryFallback(t *testing.T) {
	dir := cacheTestDir(t)
	tc := cacheToolchain(t.TempDir())
	args, err := queryArgs(t.Context(), tc, t.TempDir())
	if err != nil || len(args) != 4 || args[2] != "--run" {
		t.Fatalf("missing compiler: %q, %v", args, err)
	}
	t.Setenv("GOLEAN_QUERY_CACHE", "off")
	if err := os.Remove(dir); err != nil {
		t.Fatal(err)
	}
	args, err = queryArgs(t.Context(), tc, t.TempDir())
	if err != nil || len(args) != 4 || args[2] != "--run" {
		t.Fatalf("disabled cache: %q, %v", args, err)
	}
	if _, err := os.Stat(dir); !os.IsNotExist(err) {
		t.Fatal("disabled cache created a directory")
	}
}

func TestCacheKey(t *testing.T) {
	tc := toolchain.Toolchain{Root: "/lean", Profile: toolchain.Profile{Revision: "a", Platform: "one"}}
	key, _ := queryBuild(tc)
	for _, change := range []func(*toolchain.Toolchain){
		func(tc *toolchain.Toolchain) { tc.Root = "/different" },
		func(tc *toolchain.Toolchain) { tc.Profile.Revision = "b" },
		func(tc *toolchain.Toolchain) { tc.Profile.Platform = "two" },
	} {
		next := tc
		change(&next)
		if k, _ := queryBuild(next); k == key {
			t.Fatal("reused key after input change")
		}
	}
}

func TestFailedQueryIsFinal(t *testing.T) {
	cacheTestDir(t)
	cache, err := cacheDir()
	if err != nil {
		t.Fatal(err)
	}
	root := t.TempDir()
	tc := cacheToolchain(root)
	if err := os.Mkdir(filepath.Join(root, "bin"), 0700); err != nil {
		t.Fatal(err)
	}
	// Record every invocation of lake env. A script retry would add a line.
	if err := os.WriteFile(filepath.Join(root, "bin", "lake"), []byte("#!/bin/sh\necho \"$2\" >> calls\nexit 1\n"), 0700); err != nil {
		t.Fatal(err)
	}
	key, _ := queryBuild(tc)
	_, err = installQuery(t.Context(), cache, key, t.TempDir(), func(stage string) error {
		return os.WriteFile(filepath.Join(stage, "query"), []byte("unused"), 0600)
	})
	if err != nil {
		t.Fatal(err)
	}
	if err := queryWithToolchain(t.Context(), tc, root, "Demo", new(Summary), "summary", "foo"); err == nil {
		t.Fatal("expected query error")
	}
	calls, err := os.ReadFile(filepath.Join(root, "calls"))
	if err != nil || bytes.Count(calls, []byte("\n")) != 1 || !bytes.HasSuffix(calls, []byte("/query\n")) {
		t.Fatalf("calls = %q: %v", calls, err)
	}
}

func TestQueryPanic(t *testing.T) {
	pin := os.Getenv("GOLEAN_TEST_RELEASE")
	if pin == "" {
		t.Skip("set GOLEAN_TEST_RELEASE")
	}
	ctx := t.Context()
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "lean-toolchain"), []byte("leanprover/lean4:"+pin+"\n"), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "lakefile.toml"), []byte("name = \"panicprobe\"\n"), 0600); err != nil {
		t.Fatal(err)
	}
	tc, err := toolchain.Subprocess(ctx, dir)
	if err != nil {
		t.Fatal(err)
	}
	old := source
	defer func() { source = old }()
	source = []byte(`def main (args : List String) : IO Unit := do
  let a : Array Nat := #[]
  IO.FS.writeFile "continued" s!"{a[args.length]!}"
`)
	t.Setenv("LEAN_ABORT_ON_PANIC", "0")
	cache := cacheTestDir(t)
	for _, mode := range []string{"off", cache} {
		t.Setenv("GOLEAN_QUERY_CACHE", mode)
		if mode == cache {
			if _, err := cachedQuery(ctx, tc, t.TempDir()); err != nil {
				t.Fatal(err)
			}
		}
		var rows []Summary
		err = queryWithToolchain(ctx, tc, dir, "Demo", &rows, "summary", "bad")
		var exit *exec.ExitError
		if !errors.As(err, &exit) || !strings.Contains(err.Error(), "index out of bounds") || strings.Contains(err.Error(), "continued ") {
			t.Errorf("one-shot %s: %v", mode, err)
		}
		marker := filepath.Join(dir, "continued")
		if _, err := os.Stat(marker); !os.IsNotExist(err) {
			t.Fatal("one-shot continued after panic")
		}
		s, err := OpenSession(ctx, tc, dir)
		if s != nil {
			s.Close()
		}
		if _, err := os.Stat(marker); !os.IsNotExist(err) {
			t.Fatal("session continued after panic")
		}
		if err == nil || !strings.Contains(err.Error(), "index out of bounds") {
			t.Errorf("session %s: %v", mode, err)
		}
	}
}
