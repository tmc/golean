package main

import (
	"testing"

	"github.com/tmc/golean/toolchain"
)

func TestIncompatibleRuntime(t *testing.T) {
	for _, release := range []string{"v4.36.0", "v4.29.1"} {
		if checkRuntime(toolchain.Profile{Release: release, Platform: "darwin-arm64"}, "incorrect") == nil {
			t.Fatal("accepted incompatible library")
		}
	}
}
