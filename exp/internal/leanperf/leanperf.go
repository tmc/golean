// Package leanperf finds hidden costs in built Lean modules: updates that
// copy, parameters that could be borrowed, numbers stored as heap objects
// and loops that call closures. It reads the compiler's IR, which shows the
// reference counting that the source does not.
package leanperf

import (
	"bytes"
	"context"
	_ "embed"
	"fmt"
	"os"
	"path/filepath"

	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

//go:embed dump.lean
var dump []byte

// A Report holds the findings for a set of modules.
type Report struct {
	Checked  int       `json:"checked"` // functions checked
	Findings []Finding `json:"findings"`

	// Incomplete names functions with too many paths to check for copies.
	Incomplete []string `json:"incomplete"`
}

// Inspect checks built modules of the Lake project in dir. It follows calls
// into other modules but reports only on the ones named. Modules are
// imported without running their initializers; Lake still evaluates the
// project's configuration, so use trusted projects.
func Inspect(ctx context.Context, dir string, modules ...string) (*Report, error) {
	tc, err := toolchain.Subprocess(ctx, dir)
	if err != nil {
		return nil, err
	}
	out, err := dumpIR(ctx, tc, dir, modules)
	if err != nil {
		return nil, err
	}
	p, err := read(bytes.NewReader(out))
	if err != nil {
		return nil, err
	}
	return check(p), nil
}

func dumpIR(ctx context.Context, tc toolchain.Toolchain, dir string, modules []string) ([]byte, error) {
	tmp, err := os.MkdirTemp("", "leanperf")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(tmp)
	file := filepath.Join(tmp, "dump.lean")
	if err := os.WriteFile(file, dump, 0o666); err != nil {
		return nil, err
	}
	cmd := lake.Command(ctx, tc, dir, append([]string{"env", "lean", "--run", file}, modules...)...)
	cmd.Env = append(cmd.Env, "LEAN_ABORT_ON_PANIC=1")
	var stdout, stderr bytes.Buffer
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	if err := cmd.Run(); err != nil {
		return nil, fmt.Errorf("inspect %s: %w\n%s", dir, err, bytes.TrimSpace(append(stderr.Bytes(), stdout.Bytes()...)))
	}
	return stdout.Bytes(), nil
}
