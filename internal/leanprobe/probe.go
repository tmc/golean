// Package leanprobe checks GoLean workers against unprofiled Lean installations.
package leanprobe

import (
	"context"
	"crypto/rand"
	"crypto/sha256"
	"fmt"
	"os"
	"strings"
	"sync"
	"time"

	"github.com/tmc/golean/toolchain"
	"github.com/tmc/golean/worker"
)

type key struct {
	root, digest string
	source       [32]byte
}

var passed sync.Map // key -> struct{}

// Require elaborates the actual worker without running main or loading the
// project. Only successful checks can be reused, within this process.
func Require(ctx context.Context, tc toolchain.Toolchain, name string, source []byte) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if tc.ReviewedRevision() {
		return nil
	}
	k := key{tc.Root, tc.Identity().Digest, sha256.Sum256(source)}
	cache := os.Getenv("GOLEAN_QUERY_CACHE") != "off"
	if cache {
		if _, ok := passed.Load(k); ok {
			return nil
		}
	}
	if err := check(ctx, tc, source); err != nil {
		return fmt.Errorf("%s worker probe on Lean %s (%s): %w", name, tc.Profile.Release, tc.Profile.Revision, err)
	}
	if cache {
		passed.Store(k, struct{}{})
	}
	return nil
}

func check(ctx context.Context, tc toolchain.Toolchain, source []byte) error {
	dir, err := os.MkdirTemp("", "golean-probe-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(dir)
	ctx, cancel := context.WithTimeout(ctx, 2*time.Minute)
	defer cancel()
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
