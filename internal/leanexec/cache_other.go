//go:build !darwin && !linux

package leanexec

import (
	"context"
	"errors"

	"github.com/tmc/golean/toolchain"
)

func Compiled(context.Context, toolchain.Toolchain, string, []byte) (string, error) {
	return "", errors.ErrUnsupported
}
