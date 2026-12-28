package proofstate

import (
	"context"
	"crypto/sha256"
	_ "embed"
	"os"
	"path/filepath"
	"time"

	"github.com/tmc/golean/toolchain"
)

//go:embed worker.lean
var workerSource []byte

func workerHash() [32]byte {
	return sha256.Sum256(workerSource)
}

func workerArgs(ctx context.Context, tc toolchain.Toolchain, tmp string, useCache bool) ([]string, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if useCache && os.Getenv("GOLEAN_PROOFSTATE_CACHE") != "off" {
		buildCtx, cancel := context.WithTimeout(ctx, 2*time.Minute)
		defer cancel()
		if exe, err := cachedWorker(buildCtx, tc, tmp); err == nil {
			return []string{"env", exe}, nil
		}
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	path := filepath.Join(tmp, "Worker.lean")
	if err := os.WriteFile(path, workerSource, 0600); err != nil {
		return nil, err
	}
	return []string{"env", "lean", "--run", path}, nil
}
