package worker

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"os/exec"
	"time"
)

// ErrLimit indicates that a worker exceeded its output budget.
var ErrLimit = errors.New("worker output limit exceeded")

type output struct {
	buf      bytes.Buffer
	left     int
	cancel   func()
	overflow bool
}

func (w *output) Write(p []byte) (int, error) {
	if len(p) > w.left {
		w.overflow = true
		w.cancel()
		return 0, ErrLimit
	}
	w.left -= len(p)
	return w.buf.Write(p)
}

// Run executes an unstarted command with input on stdin. The caller must
// set a deadline. Limit bounds stdout in bytes. Stderr is limited to 64 KiB.
// The command cannot be reused, including after cancellation.
func Run(ctx context.Context, cmd *exec.Cmd, input []byte, limit int) ([]byte, error) {
	return run(ctx, cmd, input, limit, false)
}

// RunQuiet is like Run but rejects all output on stderr, even on success.
// Use it for workers whose panic path writes a diagnostic and returns a
// default value. Do not rely on it if diagnostics can be disabled.
func RunQuiet(ctx context.Context, cmd *exec.Cmd, input []byte, limit int) ([]byte, error) {
	return run(ctx, cmd, input, limit, true)
}

func run(ctx context.Context, cmd *exec.Cmd, input []byte, limit int, quiet bool) ([]byte, error) {
	if _, ok := ctx.Deadline(); !ok || limit <= 0 {
		return nil, errors.New("worker needs a deadline and positive output limit")
	}
	if cmd.Process != nil || cmd.Stdin != nil || cmd.Stdout != nil || cmd.Stderr != nil || cmd.SysProcAttr != nil {
		return nil, errors.New("worker requires an unused command with default streams and process attributes")
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	cmd.WaitDelay = time.Second
	cmd.Stdin = bytes.NewReader(input)
	isolate(cmd)
	// Start before installing cancellation so cmd.Process is available.
	done := make(chan struct{})
	stop := func() { terminate(cmd) }
	out, diag := output{left: limit, cancel: stop}, output{left: 64 << 10, cancel: stop}
	cmd.Stdout, cmd.Stderr = &out, &diag
	if err := cmd.Start(); err != nil {
		return nil, err
	}
	cancel := context.AfterFunc(ctx, func() { stop(); close(done) })
	err := cmd.Wait()
	if !cancel() {
		<-done
	}
	if ctx.Err() != nil {
		return nil, ctx.Err()
	}
	if out.overflow || diag.overflow {
		return nil, ErrLimit
	}
	if err != nil {
		return nil, fmt.Errorf("%s: %w: %s", cmd.Path, err, diag.buf.String())
	}
	if quiet && diag.buf.Len() > 0 {
		return nil, fmt.Errorf("%s: unexpected stderr: %s", cmd.Path, diag.buf.String())
	}
	return out.buf.Bytes(), nil
}
