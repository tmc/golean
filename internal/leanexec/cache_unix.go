//go:build darwin || linux

package leanexec

import (
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"runtime"
	"syscall"
	"time"

	"github.com/tmc/golean/toolchain"
)

func queryBuild(tc toolchain.Toolchain, source []byte) (string, [][]string) {
	commands := [][]string{
		{"lean", "-c", "Query.c", "Query.lean"},
		{"leanc", "-O0", "-o", "query", "Query.c", "-lleanshared", "-Wl,-rpath," + filepath.Join(tc.Root, "lib", "lean")},
	}
	key := fmt.Sprintf("%q %q %s %s %x %q", tc.Profile.Revision, tc.Profile.Platform, runtime.GOOS, runtime.GOARCH, sha256.Sum256(source), commands)
	return fmt.Sprintf("%x", sha256.Sum256([]byte(key))), commands
}

func privateDir(path string) error {
	fi, err := os.Lstat(path)
	if err != nil {
		return err
	}
	if !fi.IsDir() || fi.Mode().Perm() != 0700 || fi.Sys().(*syscall.Stat_t).Uid != uint32(os.Geteuid()) {
		return fmt.Errorf("not a private directory: %s", path)
	}
	return nil
}

func cacheDir() (string, error) {
	dir := os.Getenv("GOLEAN_QUERY_CACHE")
	if dir == "" {
		base, err := os.UserCacheDir()
		if err != nil {
			return "", err
		}
		dir = filepath.Join(base, "golean-query")
	}
	if !filepath.IsAbs(dir) || filepath.Clean(dir) != dir {
		return "", fmt.Errorf("invalid query cache path %q", dir)
	}
	parent := filepath.Dir(dir)
	real, err := filepath.EvalSymlinks(parent)
	if err != nil || real != parent {
		return "", fmt.Errorf("unresolved query cache parent %s", parent)
	}
	if err := os.Mkdir(dir, 0700); err != nil && !errors.Is(err, os.ErrExist) {
		return "", err
	}
	return dir, privateDir(dir)
}

// Lock the directory itself. Concurrent callers wait for a complete
// publication or cancellation, never for a stale lock file.
func lockDir(ctx context.Context, dir string) (*os.File, error) {
	f, err := os.OpenFile(dir, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_DIRECTORY, 0)
	if err != nil {
		return nil, err
	}
	for {
		err = syscall.Flock(int(f.Fd()), syscall.LOCK_EX|syscall.LOCK_NB)
		if err == nil {
			return f, nil
		}
		if !errors.Is(err, syscall.EWOULDBLOCK) {
			f.Close()
			return nil, err
		}
		select {
		case <-ctx.Done():
			f.Close()
			return nil, ctx.Err()
		case <-time.After(25 * time.Millisecond):
		}
	}
}

// Compiled returns a private executable copy or an error if compilation is unavailable.
func Compiled(ctx context.Context, tc toolchain.Toolchain, tmp string, source []byte) (string, error) {
	dir, err := cacheDir()
	if err != nil {
		return "", err
	}
	key, commands := queryBuild(tc, source)
	return installQuery(ctx, dir, key, tmp, func(build string) error {
		if err := os.WriteFile(filepath.Join(build, "Query.lean"), source, 0600); err != nil {
			return err
		}
		for _, args := range commands {
			cmd := tc.Command(ctx, args[0], args[1:]...)
			cmd.Env = append(cmd.Env, "LEAN_ABORT_ON_PANIC=1")
			cmd.Dir = build
			if out, err := cmd.CombinedOutput(); err != nil {
				return fmt.Errorf("%s: %w: %s", args[0], err, out)
			}
		}
		return nil
	})
}

func installQuery(ctx context.Context, dir, key, tmp string, build func(string) error) (string, error) {
	lock, err := lockDir(ctx, dir)
	if err != nil {
		return "", err
	}
	defer lock.Close()
	entry := filepath.Join(dir, key)
	data, err := verifiedQuery(entry)
	if err != nil {
		// Only remove files we own. Never descend into an unexpected directory.
		if privateDir(entry) == nil {
			for _, name := range []string{"query", "sha256"} {
				if err := os.Remove(filepath.Join(entry, name)); err != nil && !errors.Is(err, os.ErrNotExist) {
					return "", err
				}
			}
		}
		if err := os.Remove(entry); err != nil && !errors.Is(err, os.ErrNotExist) {
			return "", err
		}
		stage, err := os.MkdirTemp(dir, "build-")
		if err != nil {
			return "", err
		}
		defer os.RemoveAll(stage)
		if err := build(stage); err != nil {
			return "", err
		}
		path := filepath.Join(stage, "query")
		data, err = readOwned(path, true)
		if err != nil {
			return "", err
		}
		sum := sha256.Sum256(data)
		if err := os.WriteFile(filepath.Join(stage, "sha256"), sum[:], 0600); err != nil {
			return "", err
		}
		for _, name := range []string{"Query.lean", "Query.c"} {
			if err := os.Remove(filepath.Join(stage, name)); err != nil && !errors.Is(err, os.ErrNotExist) {
				return "", err
			}
		}
		if err := os.Rename(stage, entry); err != nil {
			return "", err
		}
		data, err = verifiedQuery(entry)
		if err != nil {
			return "", err
		}
	}
	// Execute a private copy of the verified bytes. A later change to the
	// cache cannot change which bytes Lake starts.
	path := filepath.Join(tmp, "query")
	if err := os.WriteFile(path, data, 0700); err != nil {
		return "", err
	}
	return path, nil
}

func readOwned(path string, fresh bool) ([]byte, error) {
	f, err := os.OpenFile(path, os.O_RDONLY|syscall.O_NOFOLLOW|syscall.O_NONBLOCK, 0)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	fi, err := f.Stat()
	if err != nil {
		return nil, err
	}
	if !fi.Mode().IsRegular() || fi.Sys().(*syscall.Stat_t).Uid != uint32(os.Geteuid()) {
		return nil, fmt.Errorf("invalid cached file %s", path)
	}
	// The linker respects the caller's umask, including 0002. Normalize
	// only its fresh output, never an existing cache entry.
	if fresh {
		if err := f.Chmod(0600); err != nil {
			return nil, err
		}
	} else if fi.Mode().Perm() != 0600 {
		return nil, fmt.Errorf("unexpected permissions on %s", path)
	}
	if fi.Size() > 128<<20 {
		return nil, fmt.Errorf("oversized cache file %s", path)
	}
	return io.ReadAll(io.LimitReader(f, fi.Size()))
}

func verifiedQuery(dir string) ([]byte, error) {
	if err := privateDir(dir); err != nil {
		return nil, err
	}
	sum, err := readOwned(filepath.Join(dir, "sha256"), false)
	if err != nil {
		return nil, err
	}
	data, err := readOwned(filepath.Join(dir, "query"), false)
	if err != nil {
		return nil, err
	}
	if len(data) == 0 || len(sum) != sha256.Size || sha256.Sum256(data) != [sha256.Size]byte(sum) {
		return nil, fmt.Errorf("query checksum mismatch")
	}
	return data, nil
}
