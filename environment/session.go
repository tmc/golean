package environment

import (
	"bufio"
	"bytes"
	"context"
	"crypto/rand"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"sync"
	"time"

	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

// ErrSessionClosed indicates that a worker has been closed or invalidated.
var ErrSessionClosed = errors.New("environment session is closed")

// ErrQuery identifies a request rejected by a responsive session worker.
// The next request can reuse the worker.
var ErrQuery = errors.New("query")

// ErrInputsChanged indicates project build inputs changed during a session operation.
var ErrInputsChanged = errors.New("project inputs changed")

// Session reuses a Lean worker and one imported environment. Switching
// modules or rebuilding project-local inputs starts a new worker. Reopen
// after changing external dependencies, linked directories or native plugins.
// Only open sessions on trusted projects.
type Session struct {
	mu           sync.Mutex
	tc           toolchain.Toolchain
	root, module string
	digest       [32]byte
	cmd          *exec.Cmd
	in           io.WriteCloser
	outFile      *os.File
	out          *bufio.Reader
	stderr       stderrBuffer
	tmpDir       string
	closed       bool
}

type stderrBuffer struct {
	mu  sync.Mutex
	buf bytes.Buffer
}

func (b *stderrBuffer) Write(p []byte) (int, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	if rem := (64 << 10) - b.buf.Len(); rem > 0 {
		b.buf.Write(p[:min(len(p), rem)])
	}
	return len(p), nil
}

// OpenSession starts a persistent inspection worker for project directory root
// using the verified toolchain tc. The context bounds startup only.
// Close the session when finished. Canceling an in-flight exchange
// closes the worker. Reopen after [ErrSessionClosed].
func OpenSession(ctx context.Context, tc toolchain.Toolchain, root string) (*Session, error) {
	absRoot, err := filepath.Abs(root)
	if err != nil {
		return nil, err
	}
	digest, err := buildDigest(ctx, absRoot)
	if err != nil {
		return nil, err
	}
	tmp, err := os.MkdirTemp("", "golean-env-session-")
	if err != nil {
		return nil, err
	}
	s := &Session{tc: tc, root: absRoot, tmpDir: tmp, digest: digest}
	if err := s.start(ctx); err != nil {
		os.RemoveAll(tmp)
		return nil, err
	}
	pingCtx := ctx
	if _, ok := pingCtx.Deadline(); !ok {
		var cancel context.CancelFunc
		pingCtx, cancel = context.WithTimeout(ctx, 2*time.Minute)
		defer cancel()
	}
	if err := s.Ping(pingCtx); err != nil {
		s.Close()
		return nil, fmt.Errorf("initialize environment session: %w: %s", err, s.Stderr())
	}
	return s, nil
}

func (s *Session) start(ctx context.Context) error {
	if err := lake.Check(ctx, s.tc, s.root); err != nil {
		return err
	}
	args, err := queryArgs(ctx, s.tc, s.tmpDir)
	if err != nil {
		return err
	}
	cmd := lake.Command(context.Background(), s.tc, s.root, append(args, "--serve")...)
	cmd.Env = append(cmd.Env, "LEAN_ABORT_ON_PANIC=1")
	isolateProcessGroup(cmd)
	cmd.WaitDelay = time.Second

	cmd.Stderr = &s.stderr
	in, err := cmd.StdinPipe()
	if err != nil {
		return err
	}
	pr, pw, err := os.Pipe()
	if err != nil {
		in.Close()
		return err
	}
	cmd.Stdout = pw
	if err := cmd.Start(); err != nil {
		in.Close()
		pr.Close()
		pw.Close()
		return err
	}
	_ = pw.Close()
	s.cmd = cmd
	s.in = in
	s.outFile = pr
	s.out = bufio.NewReaderSize(pr, 64<<10)

	return nil
}

// Stderr returns up to the first 64 KiB written to stderr by the worker.
func (s *Session) Stderr() string {
	s.stderr.mu.Lock()
	defer s.stderr.mu.Unlock()
	return s.stderr.buf.String()
}

// Close terminates the worker process and cleans up its temporary script.
func (s *Session) Close() error {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.closeLocked()
	return nil
}

func (s *Session) closeLocked() {
	if s.closed {
		return
	}
	s.closed = true
	s.stop()
	if s.tmpDir != "" {
		_ = os.RemoveAll(s.tmpDir)
	}
}

func (s *Session) stop() {
	if s.in != nil {
		_ = s.in.Close()
	}
	killProcessGroup(s.cmd)
	if s.cmd != nil && s.cmd.Process != nil {
		_ = s.cmd.Wait()
	}
	if s.outFile != nil {
		_ = s.outFile.Close()
	}
	s.in = nil
	s.outFile = nil
	s.out = nil
	s.cmd = nil
}

type serveRequest struct {
	Nonce           string   `json:"nonce"`
	Op              string   `json:"op"`
	Module          string   `json:"module,omitempty"`
	Names           []string `json:"names,omitempty"`
	IncludeTypeExpr bool     `json:"includeTypeExpr"`
}

// Ping verifies that the persistent Lean worker is alive and responsive.
func (s *Session) Ping(ctx context.Context) error {
	var resp struct {
		OK bool `json:"ok"`
	}
	if err := s.call(ctx, serveRequest{Op: "ping"}, &resp); err != nil {
		return err
	}
	if !resp.OK {
		return errors.New("environment session ping failed")
	}
	return nil
}

// List returns the sorted, non-internal declarations defined in module.
func (s *Session) List(ctx context.Context, module string) ([]string, error) {
	var r struct{ Names []string }
	if err := s.call(ctx, serveRequest{Op: "list", Module: module}, &r); err != nil {
		return nil, err
	}
	if r.Names == nil {
		return nil, fmt.Errorf("missing declaration list")
	}
	return r.Names, nil
}

// Lookup reads a fully qualified declaration visible from module.
func (s *Session) Lookup(ctx context.Context, module, name string) (*Declaration, error) {
	if name == "" {
		return nil, fmt.Errorf("empty declaration name")
	}
	var d Declaration
	if err := s.call(ctx, serveRequest{Op: "lookup", Module: module, Names: []string{name}}, &d); err != nil {
		return nil, err
	}
	if d.Name != name || d.Kind == "" || len(d.TypeExpr) == 0 || d.Axioms == nil {
		return nil, fmt.Errorf("incomplete declaration for %q", name)
	}
	return &d, nil
}

// Summarize reads declaration summaries in request order in a single batch.
func (s *Session) Summarize(ctx context.Context, module string, names ...string) ([]Summary, error) {
	if len(names) == 0 {
		return nil, fmt.Errorf("no declarations requested")
	}
	for _, n := range names {
		if n == "" {
			return nil, fmt.Errorf("empty declaration name")
		}
	}
	var rows []Summary
	if err := s.call(ctx, serveRequest{Op: "summary", Module: module, Names: names}, &rows); err != nil {
		return nil, err
	}
	if len(rows) != len(names) {
		return nil, fmt.Errorf("got %d summaries for %d declarations", len(rows), len(names))
	}
	for i, row := range rows {
		if row.Name != names[i] || row.Module == "" || row.Kind == "" || row.Type == "" || row.Axioms == nil {
			return nil, fmt.Errorf("incomplete summary for %q", names[i])
		}
	}
	return rows, nil
}

// Inspect returns full [Inspection] records for names (or all non-internal
// declarations defined in module when names is empty).
func (s *Session) Inspect(ctx context.Context, module string, names ...string) ([]Inspection, error) {
	for _, n := range names {
		if n == "" {
			return nil, fmt.Errorf("empty declaration name")
		}
	}
	var rows []Inspection
	req := serveRequest{
		Op:              "inspect",
		Module:          module,
		Names:           names,
		IncludeTypeExpr: true,
	}
	if err := s.call(ctx, req, &rows); err != nil {
		return nil, err
	}
	if err := finalizeInspections(rows, names); err != nil {
		return nil, err
	}
	return rows, nil
}

func (s *Session) call(ctx context.Context, req serveRequest, out any) error {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return ErrSessionClosed
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	if req.Op == "ping" {
		return s.exchange(ctx, req, out)
	}
	if req.Module == "" {
		return errors.New("empty module")
	}
	digest, err := buildDigest(ctx, s.root)
	if err != nil {
		return err
	}
	if (s.module != "" && s.module != req.Module) || s.digest != digest {
		s.stop()
		if err := s.start(ctx); err != nil {
			s.closeLocked()
			return err
		}
	}
	s.module, s.digest = req.Module, digest
	queryErr := s.exchange(ctx, req, out)
	if s.closed {
		return queryErr
	}
	if err := finishQuery(ctx, s.tc, s.root, req.Module, digest, out); err != nil {
		s.closeLocked()
		if strings.Contains(err.Error(), "project inputs changed") {
			return fmt.Errorf("%w: %v", ErrInputsChanged, err)
		}
		return err
	}
	return queryErr
}

// exchange sends a single request with s.mu held.
func (s *Session) exchange(ctx context.Context, req serveRequest, out any) error {
	req.Nonce = rand.Text()
	line, err := json.Marshal(req)
	if err != nil {
		return err
	}
	line = append(line, '\n')

	type result struct {
		payload  []byte
		queryErr error
		ioErr    error
	}
	ch := make(chan result, 1)
	in, reader := s.in, s.out
	go func() {
		if _, err := in.Write(line); err != nil {
			ch <- result{ioErr: err}
			return
		}
		okPrefix := []byte("query " + req.Nonce + " ")
		errPrefix := []byte("error " + req.Nonce + " ")
		const maxLineBytes = 64 << 20
		for {
			raw, err := readLineBounded(reader, maxLineBytes)
			if err != nil {
				ch <- result{ioErr: err}
				return
			}
			raw = bytes.TrimRight(raw, "\r\n")
			if rest, ok := bytes.CutPrefix(raw, okPrefix); ok {
				ch <- result{payload: rest}
				return
			}
			if bytes.HasPrefix(raw, []byte("error  ")) {
				ch <- result{ioErr: fmt.Errorf("worker error without nonce: %s", raw)}
				return
			}
			if rest, ok := bytes.CutPrefix(raw, errPrefix); ok {
				var msg string
				if err := json.Unmarshal(rest, &msg); err != nil || msg == "" {
					ch <- result{ioErr: errors.New("invalid worker error response")}
					return
				}
				ch <- result{queryErr: fmt.Errorf("%w %s: %s", ErrQuery, req.Module, msg)}
				return
			}
		}
	}()

	select {
	case <-ctx.Done():
		if s.in != nil {
			_ = s.in.Close()
			s.in = nil
		}
		killProcessGroup(s.cmd)
		if s.cmd != nil && s.cmd.Process != nil {
			_ = s.cmd.Wait()
		}
		if s.outFile != nil {
			select {
			case <-ch:
			case <-time.After(time.Second):
				_ = s.outFile.Close()
				s.outFile = nil
				<-ch
			}
		}
		s.closeLocked()
		return ctx.Err()
	case r := <-ch:
		if r.ioErr != nil {
			s.closeLocked()
			return fmt.Errorf("environment session %s: %w", req.Op, r.ioErr)
		}
		if r.queryErr != nil {
			return r.queryErr
		}
		if err := json.Unmarshal(r.payload, out); err != nil {
			s.closeLocked()
			return fmt.Errorf("decode %s response: %w", req.Op, err)
		}
		return nil
	}
}

func readLineBounded(r *bufio.Reader, limit int) ([]byte, error) {
	var buf bytes.Buffer
	for {
		chunk, isPrefix, err := r.ReadLine()
		if err != nil {
			return nil, err
		}
		if buf.Len()+len(chunk) > limit {
			return nil, errors.New("environment session line exceeds limit")
		}
		buf.Write(chunk)
		if !isPrefix {
			return buf.Bytes(), nil
		}
	}
}
