// Package leanexec prepares embedded Lean programs for use with lake env.
package leanexec

import (
	"context"
	"os"
	"path/filepath"
	"time"

	"github.com/tmc/golean/internal/leanprobe"
	"github.com/tmc/golean/toolchain"
)

// Args returns lake arguments for source in the caller’s private temporary
// directory. Only preparation may fall back to the script. Once started,
// the worker’s result is final.
func Args(ctx context.Context, tc toolchain.Toolchain, tmp, name string, source []byte) ([]string, error) {
	if err := leanprobe.Require(ctx, tc, name, source); err != nil {
		return nil, err
	}
	if os.Getenv("GOLEAN_QUERY_CACHE") != "off" {
		buildCtx, cancel := context.WithTimeout(ctx, 2*time.Minute)
		defer cancel()
		if exe, err := Compiled(buildCtx, tc, tmp, source); err == nil {
			return []string{"env", exe}, nil
		}
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	path := filepath.Join(tmp, "Query.lean")
	if err := os.WriteFile(path, source, 0600); err != nil {
		return nil, err
	}
	return []string{"env", "lean", "--run", path}, nil
}
