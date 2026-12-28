//go:build !darwin && !linux

package proofstate

import (
	"context"
	"errors"

	"github.com/tmc/golean/toolchain"
)

func cachedWorker(context.Context, toolchain.Toolchain, string) (string, error) {
	return "", errors.ErrUnsupported
}
