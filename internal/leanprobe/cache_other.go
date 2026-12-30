//go:build !darwin && !linux

package leanprobe

import (
	"context"

	"github.com/tmc/golean/toolchain"
)

func checkWithDiskCache(context.Context, toolchain.Toolchain, probeMeta, []byte) (bool, error) {
	return false, nil
}
