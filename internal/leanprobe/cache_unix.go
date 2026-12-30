//go:build darwin || linux

package leanprobe

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"syscall"
	"time"

	"github.com/tmc/golean/toolchain"
)

const maxProbeEntryBytes = 16 << 10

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
		dir = filepath.Join(base, "golean-probe")
	}
	if dir == "off" {
		return "", errors.New("probe cache disabled")
	}
	if !filepath.IsAbs(dir) || filepath.Clean(dir) != dir {
		return "", fmt.Errorf("invalid probe cache path %q", dir)
	}
	parent := filepath.Dir(dir)
	real, err := filepath.EvalSymlinks(parent)
	if err != nil || real != parent {
		return "", fmt.Errorf("unresolved probe cache parent %s", parent)
	}
	if err := os.Mkdir(dir, 0700); err != nil && !errors.Is(err, os.ErrExist) {
		return "", err
	}
	return dir, privateDir(dir)
}

// Lock the directory itself so concurrent callers wait for publication or
// cancellation rather than racing on duplicate probes or stale lock files.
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

func entryPath(dir string, meta probeMeta) string {
	return filepath.Join(dir, "probe-"+meta.keyHex())
}

func readOwnedEntry(path string) ([]byte, error) {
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
		return nil, fmt.Errorf("invalid cached probe entry %s", path)
	}
	if fi.Mode().Perm() != 0600 {
		return nil, fmt.Errorf("unexpected permissions on %s", path)
	}
	if fi.Size() == 0 || fi.Size() > maxProbeEntryBytes {
		return nil, fmt.Errorf("invalid cache entry size on %s", path)
	}
	return io.ReadAll(io.LimitReader(f, maxProbeEntryBytes))
}

func verifyDiskEntry(path string, want probeMeta) bool {
	data, err := readOwnedEntry(path)
	if err != nil {
		return false
	}
	var got probeMeta
	if err := json.Unmarshal(data, &got); err != nil {
		return false
	}
	return got == want
}

func writeDiskEntry(dir, path string, meta probeMeta) error {
	if err := privateDir(dir); err != nil {
		return err
	}
	data, err := json.Marshal(meta)
	if err != nil {
		return err
	}
	f, err := os.CreateTemp(dir, "probe-tmp-")
	if err != nil {
		return err
	}
	tmpPath := f.Name()
	cleanup := true
	defer func() {
		if cleanup {
			_ = os.Remove(tmpPath)
		}
	}()
	if err := f.Chmod(0600); err != nil {
		_ = f.Close()
		return err
	}
	if _, err := f.Write(data); err != nil {
		_ = f.Close()
		return err
	}
	if err := f.Close(); err != nil {
		return err
	}
	if err := os.Rename(tmpPath, path); err != nil {
		return err
	}
	cleanup = false
	return nil
}

// checkWithDiskCache returns (true, nil) on a verified cache hit or a fresh
// probe that succeeded (storing the positive hint best-effort), (false, nil) if
// the disk cache cannot be opened or locked (so the caller fails open to an
// uncached probe), or (false, err) on context cancellation or probe failure.
func checkWithDiskCache(ctx context.Context, tc toolchain.Toolchain, meta probeMeta, source []byte) (bool, error) {
	dir, err := cacheDir()
	if err != nil {
		return false, nil
	}
	lock, err := lockDir(ctx, dir)
	if err != nil {
		if ctx.Err() != nil {
			return false, ctx.Err()
		}
		return false, nil
	}
	defer lock.Close()

	path := entryPath(dir, meta)
	if verifyDiskEntry(path, meta) {
		return true, nil
	}

	if err := check(ctx, tc, source); err != nil {
		return false, err
	}
	_ = writeDiskEntry(dir, path, meta)
	return true, nil
}
