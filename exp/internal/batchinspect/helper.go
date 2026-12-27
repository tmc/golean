package batchinspect

import (
	"context"
	"crypto/sha256"
	"fmt"
	"os"
	"path/filepath"
	"time"

	"github.com/tmc/golean/environment"
	"github.com/tmc/golean/internal/leanquery"
	"github.com/tmc/golean/toolchain"
)

var source = []byte(leanquery.Prelude + leanquery.Query)

// QueryHash returns the SHA-256 digest of the embedded Lean inspection script.
func QueryHash() [32]byte {
	return sha256.Sum256(source)
}

func verifyQueryHash() error {
	got := QueryHash()
	want := environment.QueryHash()
	if got != want {
		return fmt.Errorf("batchinspect query hash %x does not match environment %x", got, want)
	}
	return nil
}

// queryArgs selects a compiled cached query binary or falls back to lean --run.
// It matches environment's queryArgs selection and shares $GOLEAN_QUERY_CACHE.
func queryArgs(ctx context.Context, tc toolchain.Toolchain, tmp string) ([]string, error) {
	if err := ctx.Err(); err != nil {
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
