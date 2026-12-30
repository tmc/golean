package environment

import (
	"context"

	"github.com/tmc/golean/internal/leanexec"
	"github.com/tmc/golean/toolchain"
)

func queryArgs(ctx context.Context, tc toolchain.Toolchain, tmp string) ([]string, error) {
	return leanexec.Args(ctx, tc, tmp, "environment", source)
}
