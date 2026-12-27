//go:build !darwin && !linux

package environment

import (
	"context"
	"errors"

	"github.com/tmc/golean/toolchain"
)

func cachedQuery(context.Context, toolchain.Toolchain, string) (string, error) {
	return "", errors.ErrUnsupported
}
