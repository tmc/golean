// Package leanprobe checks GoLean workers against unprofiled Lean installations.
package leanprobe

import (
	"context"
	"crypto/rand"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"time"

	"github.com/tmc/golean/toolchain"
	"github.com/tmc/golean/worker"
)

const (
	probeProtocol          = "leanprobe/v1:lean --stdin LEAN_ABORT_ON_PANIC=1 #eval IO.println marker"
	maxLeanExecutableBytes = 256 << 20
)

type probeMeta struct {
	Protocol, Root, LeanPath, Identity string
	LeanSHA256, SourceSHA256           string
}

var passed sync.Map // probeMeta -> struct{}

// Require elaborates the actual worker without running main or loading the
// project. Only successful checks are cached as compatibility hints (in memory
// and, on darwin/linux unless GOLEAN_QUERY_CACHE=off, in a private per-user
// directory) bound to installation identity, path, script, probe protocol, and
// the Lean executable digest. Unusable or corrupt cache state fails open to a
// fresh probe.
func Require(ctx context.Context, tc toolchain.Toolchain, name string, source []byte) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if tc.ReviewedRevision() {
		return nil
	}
	ctx, cancel := context.WithTimeout(ctx, 2*time.Minute)
	defer cancel()
	if err := require(ctx, tc, source); err != nil {
		return fmt.Errorf("%s worker probe on Lean %s (%s): %w", name, tc.Profile.Release, tc.Profile.Revision, err)
	}
	return ctx.Err()
}

func require(ctx context.Context, tc toolchain.Toolchain, source []byte) error {
	if os.Getenv("GOLEAN_QUERY_CACHE") == "off" {
		return check(ctx, tc, source)
	}
	meta, ok := buildProbeKey(tc, source)
	if !ok {
		return check(ctx, tc, source)
	}
	if _, ok := passed.Load(meta); ok {
		return nil
	}
	done, err := checkWithDiskCache(ctx, tc, meta, source)
	if err != nil {
		return err
	}
	if !done {
		if err := check(ctx, tc, source); err != nil {
			return err
		}
	}
	passed.Store(meta, struct{}{})
	return nil
}

func buildProbeKey(tc toolchain.Toolchain, source []byte) (probeMeta, bool) {
	path, err := tc.ToolPath("lean")
	if err != nil {
		return probeMeta{}, false
	}
	path, err = filepath.EvalSymlinks(path)
	if err != nil {
		return probeMeta{}, false
	}
	sum, err := fileSHA256(path, maxLeanExecutableBytes)
	if err != nil {
		return probeMeta{}, false
	}
	return probeMeta{
		Protocol: probeProtocol, Root: tc.Root, LeanPath: path, Identity: tc.Identity().Digest,
		LeanSHA256: fmt.Sprintf("%x", sum), SourceSHA256: fmt.Sprintf("%x", sha256.Sum256(source)),
	}, true
}

func (m probeMeta) keyHex() string {
	data, _ := json.Marshal(m)
	return fmt.Sprintf("%x", sha256.Sum256(data))
}

func fileSHA256(path string, maxBytes int64) ([32]byte, error) {
	f, err := os.Open(path)
	if err != nil {
		return [32]byte{}, err
	}
	defer f.Close()
	fi, err := f.Stat()
	if err != nil {
		return [32]byte{}, err
	}
	if !fi.Mode().IsRegular() {
		return [32]byte{}, fmt.Errorf("%s is not a regular file", path)
	}
	if fi.Size() > maxBytes {
		return [32]byte{}, fmt.Errorf("%s exceeds %d bytes", path, maxBytes)
	}
	h := sha256.New()
	n, err := io.Copy(h, io.LimitReader(f, maxBytes+1))
	if err != nil {
		return [32]byte{}, err
	}
	if n > maxBytes {
		return [32]byte{}, fmt.Errorf("%s exceeds %d bytes", path, maxBytes)
	}
	var sum [32]byte
	copy(sum[:], h.Sum(nil))
	return sum, nil
}

func check(ctx context.Context, tc toolchain.Toolchain, source []byte) error {
	dir, err := os.MkdirTemp("", "golean-probe-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(dir)
	cmd := tc.Command(ctx, "lean", "--stdin")
	cmd.Dir = dir
	cmd.Env = append(cmd.Env, "LEAN_ABORT_ON_PANIC=1")
	marker := rand.Text()
	input := append(source[:len(source):len(source)], "\n#eval IO.println \""+marker+"\"\n"...)
	out, err := worker.RunCaptured(ctx, cmd, input, 64<<10, 64<<10, false)
	if err != nil {
		return fmt.Errorf("%w: %s%s", err, out.Stdout, out.Stderr)
	}
	for _, line := range strings.Split(string(out.Stdout), "\n") {
		if line == marker {
			return nil
		}
	}
	return fmt.Errorf("missing completion marker: %s%s", out.Stdout, out.Stderr)
}
