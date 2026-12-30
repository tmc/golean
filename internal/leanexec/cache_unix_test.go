//go:build darwin || linux

package leanexec

import (
	"os"
	"path/filepath"
	"sync"
	"sync/atomic"
	"testing"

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

func TestCacheKey(t *testing.T) {
	tc := toolchain.Toolchain{Root: "/lean", Profile: toolchain.Profile{Revision: "a", Platform: "one"}}
	key, _ := queryBuild(tc, []byte("source"))
	if other, _ := queryBuild(tc, []byte("other")); other == key {
		t.Fatal("different scripts shared a binary")
	}
	for _, change := range []func(*toolchain.Toolchain){
		func(tc *toolchain.Toolchain) { tc.Root = "/different" },
		func(tc *toolchain.Toolchain) { tc.Profile.Revision = "b" },
		func(tc *toolchain.Toolchain) { tc.Profile.Platform = "two" },
	} {
		next := tc
		change(&next)
		if k, _ := queryBuild(next, []byte("source")); k == key {
			t.Fatal("reused key after input change")
		}
	}
}
