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

	if err := run(ctx, os.Args[1:], os.Stdin, os.Stdout, os.Stderr); err != nil {
		fmt.Fprintf(os.Stderr, "golean-mcp: %v\n", err)
		os.Exit(1)
	}
}

func run(ctx context.Context, args []string, stdin io.Reader, stdout, stderr io.Writer) error {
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
	defer srv.Close()

	done := make(chan error, 1)
	go func() {
		done <- srv.Serve(ctx, stdin, stdout)
	}()

	select {
	case err := <-done:
		if errors.Is(err, context.Canceled) {
			return nil
		}
		return err
	case <-ctx.Done():
		_ = srv.Close()
		return nil
	}
}
