package lake

import (
	"context"
	"fmt"
	"strings"
	"time"

	"github.com/tmc/golean/toolchain"
	"github.com/tmc/golean/worker"
)

const (
	defaultBuildTimeout     = 5 * time.Minute
	defaultBuildOutputLimit = 16 << 20
)

// BuildOptions controls how [Build] invokes Lake.
type BuildOptions struct {
	// WarningsAsErrors passes --wfail to Lake so warnings (including sorry
	// warnings) fail the build.
	WarningsAsErrors bool
	// QuietStderr rejects any output on stderr even when Lake exits 0.
	QuietStderr bool
	// OutputLimit bounds stdout and stderr capture in bytes. Zero uses 16 MiB.
	OutputLimit int
}

// BuildResult records the outcome, timing, streams, and parsed diagnostics of
// a Lake build.
type BuildResult struct {
	Targets     []string      `json:"targets,omitempty"`
	Duration    time.Duration `json:"duration"`
	Stdout      string        `json:"stdout,omitempty"`
	Stderr      string        `json:"stderr,omitempty"`
	Diagnostics []Diagnostic  `json:"diagnostics,omitempty"`
}

// Build runs `lake build` in dir with the given options and targets.
// Even when Build returns an error, the returned BuildResult contains timing,
// captured streams, and any parsed diagnostics.
func Build(ctx context.Context, t toolchain.Toolchain, dir string, opts BuildOptions, targets ...string) (*BuildResult, error) {
	if _, ok := ctx.Deadline(); !ok {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, defaultBuildTimeout)
		defer cancel()
	}
	limit := opts.OutputLimit
	if limit <= 0 {
		limit = defaultBuildOutputLimit
	}
	var args []string
	if opts.WarningsAsErrors {
		args = append(args, "--wfail")
	}
	args = append(args, "build")
	args = append(args, targets...)

	cmd := Command(ctx, t, dir, args...)
	start := time.Now()
	wres, err := worker.RunCaptured(ctx, cmd, nil, limit, limit, opts.QuietStderr)
	dur := time.Since(start)

	stdout := string(wres.Stdout)
	stderr := string(wres.Stderr)
	diags := ParseDiagnostics(stdout)
	if stderr != "" {
		diags = append(diags, ParseDiagnostics(stderr)...)
	}

	res := &BuildResult{
		Targets:     append([]string(nil), targets...),
		Duration:    dur,
		Stdout:      stdout,
		Stderr:      stderr,
		Diagnostics: diags,
	}
	if err != nil {
		label := strings.Join(targets, " ")
		if label == "" {
			label = "(default)"
		}
		return res, fmt.Errorf("lake build %s in %s: %w", label, dir, err)
	}
	return res, nil
}
