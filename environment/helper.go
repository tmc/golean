package environment

import (
	"context"
	"os"
	"path/filepath"
	"time"

	"github.com/tmc/golean/internal/leanprobe"
	"github.com/tmc/golean/toolchain"
)

// queryArgs selects an implementation before launch. A query error is
// always final, including a failure to start the chosen executable.
func queryArgs(ctx context.Context, tc toolchain.Toolchain, tmp string) ([]string, error) {
	if err := leanprobe.Require(ctx, tc, "environment", source); err != nil {
		return nil, err
	}
	if os.Getenv("GOLEAN_QUERY_CACHE") != "off" {
		buildCtx, cancel := context.WithTimeout(ctx, 2*time.Minute)
		defer cancel()
		if exe, err := cachedQuery(buildCtx, tc, tmp); err == nil {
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
