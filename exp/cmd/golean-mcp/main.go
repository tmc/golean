// Command golean-mcp runs GoLean's stdlib-only MCP stdio JSON-RPC 2.0 server
// over stdin and stdout for an explicit trusted local Lean 4 workspace.
package main

import (
	"context"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"os/signal"
	"strings"
	"syscall"

	"github.com/tmc/golean/exp/internal/mcp"
)

func main() {
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()

	if err := stdio(ctx); err != nil {
		fmt.Fprintf(os.Stderr, "golean-mcp: %v\n", err)
		os.Exit(1)
	}
}

func stdio(ctx context.Context) error {
	in, err := stream(os.Stdin)
	if err != nil {
		return err
	}
	out, err := stream(os.Stdout)
	if err != nil {
		in.Close()
		return err
	}
	return run(ctx, os.Args[1:], in, out, os.Stderr)
}

// run owns both protocol streams. Close must interrupt pending I/O.
func run(ctx context.Context, args []string, stdin io.ReadCloser, stdout io.WriteCloser, stderr io.Writer) (err error) {
	closed := make(chan error, 1)
	closeStreams := func() { closed <- errors.Join(stdin.Close(), stdout.Close()) }
	stop := context.AfterFunc(ctx, closeStreams)
	defer func() {
		if stop() {
			closeStreams()
		}
		err = errors.Join(err, <-closed)
	}()
	fs := flag.NewFlagSet("golean-mcp", flag.ContinueOnError)
	fs.SetOutput(stderr)

	var (
		root           string
		maxSessions    int
		maxStates      int
		maxHeartbeats  uint64
		timeout        = mcp.DefaultTimeout
		maxOutputBytes int
		useCache       bool
	)
	fs.StringVar(&root, "root", "", "trusted local Lean workspace root directory (required)")
	fs.IntVar(&maxSessions, "max-sessions", mcp.DefaultMaxSessions, "maximum concurrent Lean subprocess sessions")
	fs.IntVar(&maxStates, "max-states", mcp.DefaultMaxStates, "maximum live proofstate handles across sessions")
	fs.Uint64Var(&maxHeartbeats, "max-heartbeats", mcp.DefaultMaxHeartbeats, "maximum Lean heartbeats per tactic call")
	fs.DurationVar(&timeout, "timeout", mcp.DefaultTimeout, "default per-tool-call timeout")
	fs.IntVar(&maxOutputBytes, "max-output-bytes", mcp.DefaultMaxOutputBytes, "maximum serialized JSON bytes per tool response")
	fs.BoolVar(&useCache, "use-cache", true, "cache compiled proofstate worker binary per toolchain")

	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() > 0 {
		return fmt.Errorf("unexpected positional arguments: %s", strings.Join(fs.Args(), " "))
	}
	if strings.TrimSpace(root) == "" {
		return errors.New("missing required -root <dir> flag")
	}

	srv, err := mcp.NewServer(mcp.Config{
		Root:           root,
		MaxSessions:    maxSessions,
		MaxStates:      maxStates,
		MaxHeartbeats:  maxHeartbeats,
		DefaultTimeout: timeout,
		MaxOutputBytes: maxOutputBytes,
		UseCache:       useCache,
		Stderr:         stderr,
	})
	if err != nil {
		return err
	}
	// Run synchronously so no handler can outlive the server. Cancellation
	// interrupts a blocked read or write even when the peer stays connected.
	err = srv.Serve(ctx, stdin, stdout)
	if ctx.Err() != nil && (errors.Is(err, context.Canceled) || errors.Is(err, os.ErrClosed) || errors.Is(err, io.ErrClosedPipe)) {
		err = nil
	}
	return errors.Join(err, srv.Close())
}
