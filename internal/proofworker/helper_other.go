//go:build !darwin && !linux

package proofworker

import (
	"context"
	"errors"

	"github.com/tmc/golean/toolchain"
)

func cachedWorker(context.Context, toolchain.Toolchain, string) (string, error) {
	return "", errors.ErrUnsupported
}
