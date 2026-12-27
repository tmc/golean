//go:build !darwin && !linux

package batchinspect

import (
	"context"
	"errors"

	"github.com/tmc/golean/toolchain"
)

func cachedQuery(context.Context, toolchain.Toolchain, string) (string, error) {
	return "", errors.ErrUnsupported
}
