// Package lake runs Lake commands in a selected Lean installation.
package lake

import (
	"context"
	"fmt"
	"os/exec"
	"strings"

	"github.com/tmc/golean/toolchain"
)

// Command constructs a Lake command in the package directory dir.
func Command(ctx context.Context, t toolchain.Toolchain, dir string, args ...string) *exec.Cmd {
	c := t.Command(ctx, "lake", args...)
	c.Dir = dir
	return c
}

// Check verifies that Lake runs the selected compiler in dir.
func Check(ctx context.Context, t toolchain.Toolchain, dir string) error {
	out, err := Command(ctx, t, dir, "env", "lean", "--githash").Output()
	if err != nil {
		return fmt.Errorf("lake env lean: %w", err)
	}
	if strings.TrimSpace(string(out)) != t.Profile.Revision {
		return fmt.Errorf("lake selected a different Lean revision")
	}
	return nil
}
