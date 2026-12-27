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

// Result holds the captured streams and exit status of a worker command.
type Result struct {
	Stdout   []byte
	Stderr   []byte
	ExitCode int
}

// Run executes an unstarted command with input on stdin. The caller must
// set a deadline. Limit bounds stdout in bytes. Stderr is limited to 64 KiB.
// The command cannot be reused, including after cancellation.
func Run(ctx context.Context, cmd *exec.Cmd, input []byte, limit int) ([]byte, error) {
	res, err := run(ctx, cmd, input, limit, 64<<10, false)
	if err != nil {
		return nil, err
	}
	return res.Stdout, nil
}

// RunQuiet is like Run but rejects all output on stderr, even on success.
// Use it for workers whose panic path writes a diagnostic and returns a
// default value. Do not rely on it if diagnostics can be disabled.
func RunQuiet(ctx context.Context, cmd *exec.Cmd, input []byte, limit int) ([]byte, error) {
	res, err := run(ctx, cmd, input, limit, 64<<10, true)
	if err != nil {
		return nil, err
	}
	return res.Stdout, nil
}

// RunCaptured executes an unstarted command with input on stdin and returns
// both stdout and stderr bounded by stdoutLimit and stderrLimit bytes.
// On non-zero exit or quiet-stderr failure, Result still contains the captured
// streams and exit code.
func RunCaptured(ctx context.Context, cmd *exec.Cmd, input []byte, stdoutLimit, stderrLimit int, quiet bool) (Result, error) {
	return run(ctx, cmd, input, stdoutLimit, stderrLimit, quiet)
}

func run(ctx context.Context, cmd *exec.Cmd, input []byte, stdoutLimit, stderrLimit int, quiet bool) (Result, error) {
	if _, ok := ctx.Deadline(); !ok || stdoutLimit <= 0 || stderrLimit <= 0 {
		return Result{}, errors.New("worker needs a deadline and positive output limits")
	}
	if cmd.Process != nil || cmd.Stdin != nil || cmd.Stdout != nil || cmd.Stderr != nil || cmd.SysProcAttr != nil {
		return Result{}, errors.New("worker requires an unused command with default streams and process attributes")
	}
	if err := ctx.Err(); err != nil {
		return Result{}, err
	}
	cmd.WaitDelay = time.Second
	cmd.Stdin = bytes.NewReader(input)
	isolate(cmd)
	// Start before installing cancellation so cmd.Process is available.
	done := make(chan struct{})
	stop := func() { terminate(cmd) }
	out, diag := output{left: stdoutLimit, cancel: stop}, output{left: stderrLimit, cancel: stop}
	cmd.Stdout, cmd.Stderr = &out, &diag
	if err := cmd.Start(); err != nil {
		return Result{}, err
	}
	cancel := context.AfterFunc(ctx, func() { stop(); close(done) })
	err := cmd.Wait()
	if !cancel() {
		<-done
	}
	res := Result{
		Stdout: out.buf.Bytes(),
		Stderr: diag.buf.Bytes(),
	}
	if cmd.ProcessState != nil {
		res.ExitCode = cmd.ProcessState.ExitCode()
	}
	if ctx.Err() != nil {
		return res, ctx.Err()
	}
	if out.overflow || diag.overflow {
		return res, ErrLimit
	}
	if err != nil {
		return res, fmt.Errorf("%s: %w: %s", cmd.Path, err, diag.buf.String())
	}
	if quiet && diag.buf.Len() > 0 {
		return res, fmt.Errorf("%s: unexpected stderr: %s", cmd.Path, diag.buf.String())
	}
	return res, nil
}
