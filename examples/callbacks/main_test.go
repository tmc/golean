package main

import (
	"testing"

	"github.com/tmc/golean/liblean"
	"github.com/tmc/golean/toolchain"
)

func TestCallbacksExample(t *testing.T) {
	if testing.Short() {
		t.Skip("short: builds the native callbacks example")
	}
	if _, err := toolchain.Open(t.Context(), liblean.HeaderRelease); err != nil {
		t.Skipf("lean %s unavailable: %v", liblean.HeaderRelease, err)
	}
	if err := run(t.Context()); err != nil {
		t.Fatal(err)
	}
}
