package batchinspect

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
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/tmc/golean/environment"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

var (
	// ErrInputsChanged indicates that project build inputs (or tracked .lean
	// sources when Options.CheckStaleSources is enabled) changed during a batch.
	// All provisional results are discarded and the worker is invalidated.
	ErrInputsChanged = errors.New("project inputs changed during batch")

	// ErrStaleBuild indicates that a tracked .lean source file is newer than
	// its built .olean artifact or a requested local module has no built .olean.
	ErrStaleBuild = errors.New("stale or missing Lean build artifacts")

	// ErrUncommitted indicates an attempt to read from a BatchResult that was
	// not committed or does not match the given ref, or to use a Tx after Do
	// has returned.
	ErrUncommitted = errors.New("batch result is not committed")

	// ErrSessionClosed indicates that the session has been closed.
	ErrSessionClosed = errors.New("batchinspect session is closed")
)

// Mode controls how a [Session] validates project build inputs.
type Mode int

const (
	// ModeMutable delegates every operation to [environment.OpenSession] so
	// project inputs are hashed before and after each individual request.
	// It is the zero-value default for mutable workspaces.
	ModeMutable Mode = iota

	// ModeImmutable opts into batch-scoped input hashing. Project inputs are
	// hashed once before a batch and once after, and all results remain
	// provisional until the closing digest matches.
	ModeImmutable
)

// String returns the mode name.
func (m Mode) String() string {
	switch m {
	case ModeMutable:
		return "mutable"
	case ModeImmutable:
		return "immutable"
	default:
		return fmt.Sprintf("mode(%d)", int(m))
	}
}

// Options configures a [Session]. The zero value selects [ModeMutable].
type Options struct {
	// OmitUsers skips scanning every imported declaration on each immutable
	// lookup. Index builders reconstruct reverse edges within their own scope.
	OmitUsers bool

	// Mode selects per-request mutable hashing (default) or explicit immutable
	// batch hashing.
	Mode Mode

	// Toolchain is an optional pre-verified toolchain for the project. When
	// nil, Open discovers the enclosing project root with toolchain.Find,
	// verifies the toolchain with toolchain.Subprocess, and runs lake.Check.
	Toolchain *toolchain.Toolchain

	// CheckStaleSources, when true in ModeImmutable, verifies before a batch
	// that tracked .lean source files are no newer than their built .olean
	// artifacts and that requested local modules have built .olean files
	// (returning ErrStaleBuild otherwise). Tracked .lean files are also hashed
	// separately before and after the batch without altering
	// Provenance.BuildSHA256, so mid-batch source edits return ErrInputsChanged.
	CheckStaleSources bool

	// BeforePreDigest, if non-nil, is called in ModeImmutable immediately
	// before computing the opening digest of a batch.
	BeforePreDigest func(ctx context.Context) error

	// BeforeRequest, if non-nil, is called in ModeImmutable immediately before
	// each worker query executes (0-indexed in execution order within a batch).
	BeforeRequest func(ctx context.Context, index int) error

	// AfterRequest, if non-nil, is called in ModeImmutable immediately after
	// each worker query completes (0-indexed in execution order within a batch).
	AfterRequest func(ctx context.Context, index int) error

	// BeforePostDigest, if non-nil, is called in ModeImmutable after all
	// worker queries in a batch succeed and immediately before computing the
	// closing digest.
	BeforePostDigest func(ctx context.Context) error
}

// Stats reports execution counters for a [Session].
// In [ModeImmutable], DigestPasses and WorkerSpawns record the exact digest
// passes and worker spawns performed by the session. In [ModeMutable], calls
// are delegated to [environment.Session], which performs one digest at open
// and two digests per request.
type Stats struct {
	DigestPasses int
	WorkerSpawns int
	BatchCount   int
	RequestCount int
}

// RequestKind identifies the operation performed by a [Request].
type RequestKind int

const (
	KindList RequestKind = iota + 1
	KindLookup
	KindSummary
	KindInspect
)

// String returns the request kind name.
func (k RequestKind) String() string {
	switch k {
	case KindList:
		return "list"
	case KindLookup:
		return "lookup"
	case KindSummary:
		return "summary"
	case KindInspect:
		return "inspect"
	default:
		return fmt.Sprintf("requestKind(%d)", int(k))
	}
}

// Request describes one inspection operation within [Session.RunBatch].
type Request struct {
	Kind   RequestKind
	Module string
	Name   string   // used by KindLookup
	Names  []string // used by KindSummary and KindInspect
}

// Result holds the validated output of one [Request] in [Session.RunBatch].
// Only the payload field matching Kind is populated.
type Result struct {
	Kind        RequestKind
	Module      string
	Names       []string
	Declaration *environment.Declaration
	Summaries   []environment.Summary
	Inspections []environment.Inspection
}

// ListRef is an opaque handle to a queued List result inside [Session.Do].
type ListRef struct {
	batchID uint64
	index   int
}

// DeclRef is an opaque handle to a queued Lookup result inside [Session.Do].
type DeclRef struct {
	batchID uint64
	index   int
}

// SummaryRef is an opaque handle to a queued Summarize result inside [Session.Do].
type SummaryRef struct {
	batchID uint64
	index   int
}

// InspectRef is an opaque handle to a queued Inspect result inside [Session.Do].
type InspectRef struct {
	batchID uint64
	index   int
}

type inspectEntry struct {
	module    string
	requested []string
	rows      []environment.Inspection
}

type summaryEntry struct {
	module string
	rows   []environment.Summary
}

type declEntry struct {
	module string
	decl   *environment.Declaration
}

// BatchResult holds the committed outputs of [Session.Do]. Results can only be
// read through typed refs returned by [Tx] once post-batch validation succeeds.
type BatchResult struct {
	sources     *inputScan
	batchID     uint64
	committed   bool
	lists       [][]string
	decls       []declEntry
	summaries   []summaryEntry
	inspections []inspectEntry
}

// Committed reports whether r passed post-batch validation.
func (r *BatchResult) Committed() bool {
	return r != nil && r.committed
}

// List returns the committed declaration names for ref.
func (r *BatchResult) List(ref ListRef) ([]string, error) {
	if r == nil || !r.committed || ref.batchID == 0 || ref.batchID != r.batchID || ref.index < 0 || ref.index >= len(r.lists) {
		return nil, ErrUncommitted
	}
	return r.lists[ref.index], nil
}

// Decl returns the committed declaration for ref.
func (r *BatchResult) Decl(ref DeclRef) (*environment.Declaration, error) {
	if r == nil || !r.committed || ref.batchID == 0 || ref.batchID != r.batchID || ref.index < 0 || ref.index >= len(r.decls) {
		return nil, ErrUncommitted
	}
	return r.decls[ref.index].decl, nil
}

// Summary returns the committed summaries for ref.
func (r *BatchResult) Summary(ref SummaryRef) ([]environment.Summary, error) {
	if r == nil || !r.committed || ref.batchID == 0 || ref.batchID != r.batchID || ref.index < 0 || ref.index >= len(r.summaries) {
		return nil, ErrUncommitted
	}
	return r.summaries[ref.index].rows, nil
}

// Inspect returns the committed inspections for ref.
func (r *BatchResult) Inspect(ref InspectRef) ([]environment.Inspection, error) {
	if r == nil || !r.committed || ref.batchID == 0 || ref.batchID != r.batchID || ref.index < 0 || ref.index >= len(r.inspections) {
		return nil, ErrUncommitted
	}
	return r.inspections[ref.index].rows, nil
}

// Session manages batched inspection queries against one Lake project.
// In [ModeMutable] it delegates to [environment.Session]; in [ModeImmutable]
// it reuses a warm Lean worker across batches and validates project inputs
// once before and once after each batch.
type Session struct {
	mu      sync.Mutex
	statsMu sync.Mutex
	stats   Stats

	tc   toolchain.Toolchain
	root string
	opts Options

	// ModeMutable delegate state.
	envSession *environment.Session
	envModule  string

	// ModeImmutable worker state.
	module    string
	hasDigest bool
	digest    [32]byte
	srcDigest [32]byte
	cmd       *exec.Cmd
	in        io.WriteCloser
	outFile   *os.File
	out       *bufio.Reader
	stderr    stderrBuffer
	tmpDir    string

	nextBatchID uint64
	closed      bool
}

type stderrBuffer struct {
	mu  sync.Mutex
	buf bytes.Buffer
}

func (b *stderrBuffer) Reset() {
	b.mu.Lock()
	defer b.mu.Unlock()
	b.buf.Reset()
}

func (b *stderrBuffer) Write(p []byte) (int, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	if rem := (64 << 10) - b.buf.Len(); rem > 0 {
		b.buf.Write(p[:min(len(p), rem)])
	}
	return len(p), nil
}

func (b *stderrBuffer) String() string {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.buf.String()
}

// Open starts an inspection session for project directory dir.
// When opts.Toolchain is nil, Open resolves the project root with
// [toolchain.Find], checks the toolchain with [toolchain.Subprocess], and
// verifies Lake with [lake.Check]. When opts.Toolchain is non-nil, dir is used
// directly as the project root.
func Open(ctx context.Context, dir string, opts Options) (*Session, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if opts.Mode != ModeMutable && opts.Mode != ModeImmutable {
		return nil, fmt.Errorf("invalid batchinspect mode %d", opts.Mode)
	}
	if err := verifyQueryHash(); err != nil {
		return nil, err
	}

	var (
		absRoot string
		tc      toolchain.Toolchain
		err     error
	)
	if opts.Toolchain != nil {
		absRoot, err = filepath.Abs(dir)
		if err != nil {
			return nil, err
		}
		tc = *opts.Toolchain
	} else {
		root, err := toolchain.Find(dir)
		if err != nil {
			return nil, err
		}
		absRoot, err = filepath.Abs(root)
		if err != nil {
			return nil, err
		}
		tc, err = toolchain.Subprocess(ctx, absRoot)
		if err != nil {
			return nil, err
		}
		if err := lake.Check(ctx, tc, absRoot); err != nil {
			return nil, err
		}
	}

	if opts.Mode == ModeMutable {
		envSess, err := environment.OpenSession(ctx, tc, absRoot)
		if err != nil {
			return nil, err
		}
		return &Session{
			tc:         tc,
			root:       absRoot,
			opts:       opts,
			envSession: envSess,
			stats: Stats{
				DigestPasses: 1,
				WorkerSpawns: 1,
			},
		}, nil
	}

	tmp, err := os.MkdirTemp("", "golean-batch-session-")
	if err != nil {
		return nil, err
	}
	s := &Session{
		tc:     tc,
		root:   absRoot,
		opts:   opts,
		tmpDir: tmp,
	}
	if err := s.startWorkerLocked(ctx); err != nil {
		_ = os.RemoveAll(tmp)
		return nil, err
	}
	pingCtx := ctx
	if _, ok := pingCtx.Deadline(); !ok {
		var cancel context.CancelFunc
		pingCtx, cancel = context.WithTimeout(ctx, 2*time.Minute)
		defer cancel()
	}
	if err := s.pingLocked(pingCtx); err != nil {
		stderr := s.Stderr()
		_ = s.Close()
		return nil, fmt.Errorf("initialize batchinspect session: %w: %s", err, stderr)
	}
	return s, nil
}

// Run opens a temporary session for dir, runs reqs as one batch, and closes
// the session before returning.
func Run(ctx context.Context, dir string, opts Options, reqs []Request) ([]Result, error) {
	s, err := Open(ctx, dir, opts)
	if err != nil {
		return nil, err
	}
	defer s.Close()
	return s.RunBatch(ctx, reqs)
}

// Mode returns the session's configured hashing mode.
func (s *Session) Mode() Mode {
	return s.opts.Mode
}

// Stats returns a snapshot of the session's execution counters.
func (s *Session) Stats() Stats {
	s.statsMu.Lock()
	defer s.statsMu.Unlock()
	return s.stats
}

func (s *Session) addStats(digests, spawns, batches, reqs int) {
	s.statsMu.Lock()
	s.stats.DigestPasses += digests
	s.stats.WorkerSpawns += spawns
	s.stats.BatchCount += batches
	s.stats.RequestCount += reqs
	s.statsMu.Unlock()
}

// Stderr returns up to the first 64 KiB written to stderr by the worker.
func (s *Session) Stderr() string {
	if s.opts.Mode == ModeMutable {
		s.mu.Lock()
		es := s.envSession
		s.mu.Unlock()
		if es != nil {
			return es.Stderr()
		}
		return ""
	}
	return s.stderr.String()
}

// Ping checks that the session's worker is alive without hashing build inputs.
func (s *Session) Ping(ctx context.Context) error {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return ErrSessionClosed
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	if s.opts.Mode == ModeMutable {
		es, err := s.ensureEnvSessionLocked(ctx)
		if err != nil {
			return err
		}
		if err := es.Ping(ctx); err != nil {
			s.resetEnvSessionLocked()
			return err
		}
		return nil
	}
	if s.cmd == nil {
		if err := s.startWorkerLocked(ctx); err != nil {
			return err
		}
	}
	return s.pingLocked(ctx)
}

// Invalidate terminates any running worker process and clears cached build
// digest state so the next batch starts a fresh worker. It does not close the
// session.
func (s *Session) Invalidate() error {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return ErrSessionClosed
	}
	if s.opts.Mode == ModeMutable {
		s.resetEnvSessionLocked()
		return nil
	}
	s.invalidateWorkerLocked()
	return nil
}

// Close terminates the worker process and cleans up temporary files.
func (s *Session) Close() error {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return nil
	}
	s.closed = true
	if s.envSession != nil {
		_ = s.envSession.Close()
		s.envSession = nil
		s.envModule = ""
	}
	s.invalidateWorkerLocked()
	if s.tmpDir != "" {
		_ = os.RemoveAll(s.tmpDir)
		s.tmpDir = ""
	}
	return nil
}

func (s *Session) resetEnvSessionLocked() {
	if s.envSession != nil {
		_ = s.envSession.Close()
		s.envSession = nil
	}
	s.envModule = ""
}

func (s *Session) ensureEnvSessionLocked(ctx context.Context) (*environment.Session, error) {
	if s.envSession != nil {
		return s.envSession, nil
	}
	es, err := environment.OpenSession(ctx, s.tc, s.root)
	if err != nil {
		return nil, err
	}
	s.envSession = es
	s.envModule = ""
	s.addStats(1, 1, 0, 0)
	return es, nil
}

func (s *Session) invalidateWorkerLocked() {
	s.stopWorkerLocked()
	s.module = ""
	s.hasDigest = false
	s.digest = [32]byte{}
	s.srcDigest = [32]byte{}
}

func (s *Session) startWorkerLocked(ctx context.Context) error {
	args, err := queryArgs(ctx, s.tc, s.tmpDir)
	if err != nil {
		return err
	}
	cmd := lake.Command(context.Background(), s.tc, s.root, append(args, "--serve")...)
	cmd.Env = append(cmd.Env, "LEAN_ABORT_ON_PANIC=1")
	isolateProcessGroup(cmd)
	cmd.WaitDelay = time.Second

	s.stderr.Reset()
	cmd.Stderr = &s.stderr

	in, err := cmd.StdinPipe()
	if err != nil {
		return err
	}
	pr, pw, err := os.Pipe()
	if err != nil {
		_ = in.Close()
		return err
	}
	cmd.Stdout = pw

	if err := cmd.Start(); err != nil {
		_ = in.Close()
		_ = pr.Close()
		_ = pw.Close()
		return err
	}
	_ = pw.Close()

	s.cmd = cmd
	s.in = in
	s.outFile = pr
	s.out = bufio.NewReaderSize(pr, 64<<10)
	s.module = ""
	s.addStats(0, 1, 0, 0)
	return nil
}

func (s *Session) stopWorkerLocked() {
	if s.in != nil {
		_ = s.in.Close()
		s.in = nil
	}
	killProcessGroup(s.cmd)
	if s.cmd != nil && s.cmd.Process != nil {
		_ = s.cmd.Wait()
	}
	if s.outFile != nil {
		_ = s.outFile.Close()
		s.outFile = nil
	}
	s.out = nil
	s.cmd = nil
	s.module = ""
}

type serveRequest struct {
	Nonce           string   `json:"nonce"`
	Op              string   `json:"op"`
	Module          string   `json:"module,omitempty"`
	Names           []string `json:"names,omitempty"`
	IncludeTypeExpr bool     `json:"includeTypeExpr"`
}

func (s *Session) pingLocked(ctx context.Context) error {
	var resp struct {
		OK bool `json:"ok"`
	}
	if err := s.exchangeLocked(ctx, serveRequest{Op: "ping"}, &resp); err != nil {
		return err
	}
	if !resp.OK {
		return errors.New("batchinspect session ping failed")
	}
	return nil
}

func (s *Session) exchangeLocked(ctx context.Context, req serveRequest, out any) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	if s.cmd == nil || s.in == nil || s.out == nil {
		return errors.New("batchinspect worker is not running")
	}

	req.Nonce = rand.Text()
	line, err := json.Marshal(req)
	if err != nil {
		return err
	}
	line = append(line, '\n')

	type readResult struct {
		payload  []byte
		queryErr string
		ioErr    error
	}
	ch := make(chan readResult, 1)
	in, reader := s.in, s.out
	go func() {
		if _, err := in.Write(line); err != nil {
			ch <- readResult{ioErr: err}
			return
		}
		okPrefix := []byte("query " + req.Nonce + " ")
		errPrefix := []byte("error " + req.Nonce + " ")
		const maxLineBytes = 64 << 20
		for {
			raw, err := readLineBounded(reader, maxLineBytes)
			if err != nil {
				ch <- readResult{ioErr: err}
				return
			}
			raw = bytes.TrimRight(raw, "\r\n")
			if rest, ok := bytes.CutPrefix(raw, okPrefix); ok {
				ch <- readResult{payload: rest}
				return
			}
			if bytes.HasPrefix(raw, []byte("error  ")) {
				ch <- readResult{ioErr: fmt.Errorf("worker error without nonce: %s", raw)}
				return
			}
			if rest, ok := bytes.CutPrefix(raw, errPrefix); ok {
				var msg string
				if err := json.Unmarshal(rest, &msg); err != nil {
					msg = string(rest)
				}
				ch <- readResult{queryErr: msg}
				return
			}
		}
	}()

	select {
	case <-ctx.Done():
		// Kill the worker process group first so the stdout pipe reaches EOF
		// and the reader goroutine exits without racing on outFile.Close.
		if s.in != nil {
			_ = s.in.Close()
			s.in = nil
		}
		killProcessGroup(s.cmd)
		if s.cmd != nil && s.cmd.Process != nil {
			_ = s.cmd.Wait()
		}
		select {
		case <-ch:
		case <-time.After(time.Second):
			if s.outFile != nil {
				_ = s.outFile.Close()
				s.outFile = nil
			}
			<-ch
		}
		if s.outFile != nil {
			_ = s.outFile.Close()
			s.outFile = nil
		}
		s.out = nil
		s.cmd = nil
		s.module = ""
		s.hasDigest = false
		s.digest = [32]byte{}
		s.srcDigest = [32]byte{}
		return ctx.Err()
	case r := <-ch:
		if r.ioErr != nil {
			s.invalidateWorkerLocked()
			return fmt.Errorf("batchinspect %s: %w", req.Op, r.ioErr)
		}
		if r.queryErr != "" {
			return fmt.Errorf("query %s: %s", req.Module, r.queryErr)
		}
		if err := json.Unmarshal(r.payload, out); err != nil {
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
			return nil, errors.New("batchinspect session line exceeds limit")
		}
		buf.Write(chunk)
		if !isPrefix {
			return buf.Bytes(), nil
		}
	}
}

func validateRequest(req Request) error {
	if req.Module == "" {
		return errors.New("empty module")
	}
	switch req.Kind {
	case KindList:
		return nil
	case KindLookup:
		if req.Name == "" {
			return errors.New("empty declaration name")
		}
		return nil
	case KindSummary:
		if len(req.Names) == 0 {
			return errors.New("no declarations requested")
		}
		for _, n := range req.Names {
			if n == "" {
				return errors.New("empty declaration name")
			}
		}
		return nil
	case KindInspect:
		for _, n := range req.Names {
			if n == "" {
				return errors.New("empty declaration name")
			}
		}
		return nil
	default:
		return fmt.Errorf("invalid request kind %d", req.Kind)
	}
}

// RunBatch executes reqs and returns validated results in request order.
//
// In [ModeMutable], each request is delegated to [environment.Session] with
// per-request hashing. In [ModeImmutable], RunBatch hashes project inputs once
// before executing the grouped requests and once after; all results remain
// provisional until the closing digest matches. On any error, cancellation, or
// digest mismatch, provisional results are discarded and RunBatch returns nil.
func (s *Session) RunBatch(ctx context.Context, reqs []Request) ([]Result, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return nil, ErrSessionClosed
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	for i, req := range reqs {
		if err := validateRequest(req); err != nil {
			return nil, fmt.Errorf("request %d: %w", i, err)
		}
	}
	if len(reqs) == 0 {
		return []Result{}, nil
	}

	if s.opts.Mode == ModeMutable {
		return s.runBatchMutableLocked(ctx, reqs)
	}
	return s.runBatchImmutableLocked(ctx, reqs)
}

func (s *Session) runBatchMutableLocked(ctx context.Context, reqs []Request) ([]Result, error) {
	results := make([]Result, len(reqs))
	for i, req := range reqs {
		res, err := s.execMutableLocked(ctx, req)
		if err != nil {
			return nil, err
		}
		results[i] = res
	}
	s.addStats(0, 0, 1, 0)
	return results, nil
}

func (s *Session) execMutableLocked(ctx context.Context, req Request) (Result, error) {
	es, err := s.ensureEnvSessionLocked(ctx)
	if err != nil {
		return Result{}, err
	}
	spawns := 0
	if s.envModule != "" && s.envModule != req.Module {
		spawns = 1
	}

	var res Result
	res.Kind = req.Kind
	res.Module = req.Module
	switch req.Kind {
	case KindList:
		names, err := es.List(ctx, req.Module)
		if err != nil {
			if ctx.Err() != nil || !strings.HasPrefix(err.Error(), "query ") {
				s.resetEnvSessionLocked()
			}
			return Result{}, err
		}
		res.Names = names
	case KindLookup:
		d, err := es.Lookup(ctx, req.Module, req.Name)
		if err != nil {
			if ctx.Err() != nil || !strings.HasPrefix(err.Error(), "query ") {
				s.resetEnvSessionLocked()
			}
			return Result{}, err
		}
		res.Declaration = d
	case KindSummary:
		rows, err := es.Summarize(ctx, req.Module, req.Names...)
		if err != nil {
			if ctx.Err() != nil || !strings.HasPrefix(err.Error(), "query ") {
				s.resetEnvSessionLocked()
			}
			return Result{}, err
		}
		res.Summaries = rows
	case KindInspect:
		rows, err := es.Inspect(ctx, req.Module, req.Names...)
		if err != nil {
			if ctx.Err() != nil || !strings.HasPrefix(err.Error(), "query ") {
				s.resetEnvSessionLocked()
			}
			return Result{}, err
		}
		res.Inspections = rows
	}

	s.envModule = req.Module
	s.addStats(2, spawns, 0, 1)
	return res, nil
}

func (s *Session) beginImmutableBatchLocked(ctx context.Context, requestedModules []string) (*inputScan, error) {
	if s.opts.BeforePreDigest != nil {
		if err := s.opts.BeforePreDigest(ctx); err != nil {
			return nil, err
		}
	}
	pre, err := scanInputs(ctx, s.root, s.opts.CheckStaleSources)
	s.addStats(1, 0, 0, 0)
	if err != nil {
		return nil, err
	}
	if s.opts.CheckStaleSources {
		if err := pre.checkStaleBuilt(ctx); err != nil {
			return nil, err
		}
		for _, mod := range requestedModules {
			if err := pre.checkRequestedModule(mod); err != nil {
				return nil, err
			}
		}
		if s.hasDigest && s.digest == pre.buildDigest && s.srcDigest != pre.srcDigest {
			return nil, fmt.Errorf("%w: tracked .lean sources changed without rebuild", ErrStaleBuild)
		}
	}
	if s.hasDigest && s.digest != pre.buildDigest {
		// Project inputs changed between batches; recycle the worker so the
		// new environment is loaded cleanly.
		s.stopWorkerLocked()
	}
	s.digest = pre.buildDigest
	s.srcDigest = pre.srcDigest
	s.hasDigest = true
	return pre, nil
}

func (s *Session) commitImmutableBatchLocked(ctx context.Context, pre *inputScan) error {
	if s.opts.BeforePostDigest != nil {
		if err := s.opts.BeforePostDigest(ctx); err != nil {
			if ctx.Err() != nil {
				s.invalidateWorkerLocked()
			}
			return err
		}
	}
	if err := ctx.Err(); err != nil {
		s.invalidateWorkerLocked()
		return err
	}
	post, err := scanInputs(ctx, s.root, s.opts.CheckStaleSources)
	s.addStats(1, 0, 0, 0)
	if err != nil {
		s.invalidateWorkerLocked()
		return err
	}
	if pre.buildDigest != post.buildDigest || (s.opts.CheckStaleSources && pre.srcDigest != post.srcDigest) {
		s.invalidateWorkerLocked()
		return ErrInputsChanged
	}
	s.digest = pre.buildDigest
	s.srcDigest = pre.srcDigest
	s.hasDigest = true
	return nil
}

func (s *Session) ensureModuleLocked(ctx context.Context, module string) error {
	if s.cmd == nil {
		if err := s.startWorkerLocked(ctx); err != nil {
			return err
		}
	} else if s.module != "" && s.module != module {
		s.stopWorkerLocked()
		if err := s.startWorkerLocked(ctx); err != nil {
			return err
		}
	}
	s.module = module
	return nil
}

func (s *Session) execImmutableRequestLocked(ctx context.Context, req Request) (Result, error) {
	if err := s.ensureModuleLocked(ctx, req.Module); err != nil {
		return Result{}, err
	}
	res := Result{
		Kind:   req.Kind,
		Module: req.Module,
	}
	switch req.Kind {
	case KindList:
		var r struct{ Names []string }
		if err := s.exchangeLocked(ctx, serveRequest{Op: "list", Module: req.Module}, &r); err != nil {
			return Result{}, err
		}
		if r.Names == nil {
			return Result{}, fmt.Errorf("missing declaration list")
		}
		res.Names = r.Names
	case KindLookup:
		var d environment.Declaration
		op := "lookup"
		if s.opts.OmitUsers {
			op = "index"
		}
		if err := s.exchangeLocked(ctx, serveRequest{Op: op, Module: req.Module, Names: []string{req.Name}}, &d); err != nil {
			return Result{}, err
		}
		if d.Name != req.Name || d.Kind == "" || len(d.TypeExpr) == 0 || d.Axioms == nil {
			return Result{}, fmt.Errorf("incomplete declaration for %q", req.Name)
		}
		res.Declaration = &d
	case KindSummary:
		var rows []environment.Summary
		if err := s.exchangeLocked(ctx, serveRequest{Op: "summary", Module: req.Module, Names: req.Names}, &rows); err != nil {
			return Result{}, err
		}
		if len(rows) != len(req.Names) {
			return Result{}, fmt.Errorf("got %d summaries for %d declarations", len(rows), len(req.Names))
		}
		for i, row := range rows {
			if row.Name != req.Names[i] || row.Module == "" || row.Kind == "" || row.Type == "" || row.Axioms == nil {
				return Result{}, fmt.Errorf("incomplete summary for %q", req.Names[i])
			}
		}
		res.Summaries = rows
	case KindInspect:
		var rows []environment.Inspection
		sreq := serveRequest{
			Op:              "inspect",
			Module:          req.Module,
			Names:           req.Names,
			IncludeTypeExpr: true,
		}
		if err := s.exchangeLocked(ctx, sreq, &rows); err != nil {
			return Result{}, err
		}
		res.Inspections = rows
	default:
		return Result{}, fmt.Errorf("invalid request kind %d", req.Kind)
	}
	s.addStats(0, 0, 0, 1)
	return res, nil
}

func (s *Session) runBatchImmutableLocked(ctx context.Context, reqs []Request) ([]Result, error) {
	// Snapshot requested names slices so caller mutations cannot affect commit.
	copiedReqs := make([]Request, len(reqs))
	var mods []string
	seenMod := make(map[string]bool)
	for i, req := range reqs {
		req.Names = slices.Clone(req.Names)
		copiedReqs[i] = req
		if !seenMod[req.Module] {
			seenMod[req.Module] = true
			mods = append(mods, req.Module)
		}
	}

	pre, err := s.beginImmutableBatchLocked(ctx, mods)
	if err != nil {
		return nil, err
	}

	// Group request indices by module, running the already-loaded module first
	// when present to avoid an unnecessary worker restart.
	order := groupIndicesByModule(copiedReqs, s.module)
	prov := make([]Result, len(copiedReqs))
	for execIdx, origIdx := range order {
		if err := ctx.Err(); err != nil {
			s.invalidateWorkerLocked()
			return nil, err
		}
		if s.opts.BeforeRequest != nil {
			if err := s.opts.BeforeRequest(ctx, execIdx); err != nil {
				if ctx.Err() != nil {
					s.invalidateWorkerLocked()
				}
				return nil, err
			}
		}
		res, err := s.execImmutableRequestLocked(ctx, copiedReqs[origIdx])
		if err != nil {
			return nil, err
		}
		prov[origIdx] = res
		if s.opts.AfterRequest != nil {
			if err := s.opts.AfterRequest(ctx, execIdx); err != nil {
				if ctx.Err() != nil {
					s.invalidateWorkerLocked()
				}
				return nil, err
			}
		}
	}

	if err := s.commitImmutableBatchLocked(ctx, pre); err != nil {
		return nil, err
	}

	// Only attach Provenance and finalize inspections after validation passes.
	buildHex := fmt.Sprintf("%x", pre.buildDigest)
	queryHex := fmt.Sprintf("%x", environment.QueryHash())
	tcID := s.tc.Identity()
	for i := range prov {
		p := environment.Provenance{
			Toolchain:   tcID,
			Root:        prov[i].Module,
			BuildSHA256: buildHex,
			QuerySHA256: queryHex,
		}
		switch prov[i].Kind {
		case KindLookup:
			prov[i].Declaration.Provenance = p
		case KindSummary:
			for j := range prov[i].Summaries {
				prov[i].Summaries[j].Provenance = p
			}
		case KindInspect:
			for j := range prov[i].Inspections {
				prov[i].Inspections[j].Provenance = p
			}
			if err := finalizeInspections(prov[i].Inspections, copiedReqs[i].Names); err != nil {
				return nil, err
			}
		}
	}
	s.addStats(0, 0, 1, 0)
	return prov, nil
}

func groupIndicesByModule(reqs []Request, warmModule string) []int {
	groups := make(map[string][]int)
	var modOrder []string
	for i, req := range reqs {
		if _, exists := groups[req.Module]; !exists {
			modOrder = append(modOrder, req.Module)
		}
		groups[req.Module] = append(groups[req.Module], i)
	}
	if warmModule != "" {
		if idx := slices.Index(modOrder, warmModule); idx > 0 {
			reordered := make([]string, 0, len(modOrder))
			reordered = append(reordered, warmModule)
			reordered = append(reordered, modOrder[:idx]...)
			reordered = append(reordered, modOrder[idx+1:]...)
			modOrder = reordered
		}
	}
	order := make([]int, 0, len(reqs))
	for _, mod := range modOrder {
		order = append(order, groups[mod]...)
	}
	return order
}

// Tx executes adaptive queries inside a single [Session.Do] batch.
// Payload-bearing operations return opaque refs whose values remain hidden
// until [Session.Do] validates the closing digest and returns a committed
// [*BatchResult].
type Tx struct {
	s       *Session
	pre     *inputScan
	res     *BatchResult
	batchID uint64
	reqIdx  int
	active  bool
}

// Do runs fn inside a single batch transaction. In [ModeImmutable], project
// inputs are hashed once before fn and once after fn returns nil; all payloads
// queued through [Tx] remain inaccessible until post-batch validation passes.
// On any error, cancellation, or input change, all provisional results are
// discarded and Do returns nil.
func (s *Session) Do(ctx context.Context, fn func(tx *Tx) error) (*BatchResult, error) {
	if fn == nil {
		return nil, errors.New("nil transaction function")
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return nil, ErrSessionClosed
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}

	s.nextBatchID++
	batchID := s.nextBatchID
	res := &BatchResult{batchID: batchID}

	if s.opts.Mode == ModeMutable {
		tx := &Tx{
			s:       s,
			res:     res,
			batchID: batchID,
			active:  true,
		}
		err := fn(tx)
		tx.active = false
		if err != nil {
			return nil, err
		}
		res.committed = true
		s.addStats(0, 0, 1, 0)
		return res, nil
	}

	pre, err := s.beginImmutableBatchLocked(ctx, nil)
	if err != nil {
		return nil, err
	}

	tx := &Tx{
		s:       s,
		pre:     pre,
		res:     res,
		batchID: batchID,
		active:  true,
	}
	err = fn(tx)
	tx.active = false
	if err != nil {
		if ctx.Err() != nil {
			s.invalidateWorkerLocked()
		}
		return nil, err
	}

	if err := s.commitImmutableBatchLocked(ctx, pre); err != nil {
		return nil, err
	}

	buildHex := fmt.Sprintf("%x", pre.buildDigest)
	queryHex := fmt.Sprintf("%x", environment.QueryHash())
	tcID := s.tc.Identity()

	if s.opts.CheckStaleSources {
		res.sources = pre
	}
	for i := range res.decls {
		res.decls[i].decl.Provenance = environment.Provenance{
			Toolchain:   tcID,
			Root:        res.decls[i].module,
			BuildSHA256: buildHex,
			QuerySHA256: queryHex,
		}
	}
	for i := range res.summaries {
		p := environment.Provenance{
			Toolchain:   tcID,
			Root:        res.summaries[i].module,
			BuildSHA256: buildHex,
			QuerySHA256: queryHex,
		}
		for j := range res.summaries[i].rows {
			res.summaries[i].rows[j].Provenance = p
		}
	}
	for i := range res.inspections {
		p := environment.Provenance{
			Toolchain:   tcID,
			Root:        res.inspections[i].module,
			BuildSHA256: buildHex,
			QuerySHA256: queryHex,
		}
		for j := range res.inspections[i].rows {
			res.inspections[i].rows[j].Provenance = p
		}
		if err := finalizeInspections(res.inspections[i].rows, res.inspections[i].requested); err != nil {
			return nil, err
		}
	}

	res.committed = true
	s.addStats(0, 0, 1, 0)
	return res, nil
}

func (tx *Tx) exec(ctx context.Context, req Request) (Result, error) {
	if tx == nil || !tx.active {
		return Result{}, ErrUncommitted
	}
	if err := ctx.Err(); err != nil {
		if tx.s.opts.Mode == ModeImmutable {
			tx.s.invalidateWorkerLocked()
		}
		return Result{}, err
	}
	if err := validateRequest(req); err != nil {
		return Result{}, err
	}
	if tx.s.opts.Mode == ModeMutable {
		return tx.s.execMutableLocked(ctx, req)
	}
	if tx.s.opts.CheckStaleSources && tx.pre != nil {
		if err := tx.pre.checkRequestedModule(req.Module); err != nil {
			return Result{}, err
		}
	}
	idx := tx.reqIdx
	tx.reqIdx++
	if tx.s.opts.BeforeRequest != nil {
		if err := tx.s.opts.BeforeRequest(ctx, idx); err != nil {
			if ctx.Err() != nil {
				tx.s.invalidateWorkerLocked()
			}
			return Result{}, err
		}
	}
	res, err := tx.s.execImmutableRequestLocked(ctx, req)
	if err != nil {
		return Result{}, err
	}
	if tx.s.opts.AfterRequest != nil {
		if err := tx.s.opts.AfterRequest(ctx, idx); err != nil {
			if ctx.Err() != nil {
				tx.s.invalidateWorkerLocked()
			}
			return Result{}, err
		}
	}
	return res, nil
}

// DiscoverNames returns the sorted, non-internal declaration names defined in
// module so adaptive workflows can decide which declarations to inspect or
// look up next. It returns names only, without Provenance.
func (tx *Tx) DiscoverNames(ctx context.Context, module string) ([]string, error) {
	res, err := tx.exec(ctx, Request{Kind: KindList, Module: module})
	if err != nil {
		return nil, err
	}
	return slices.Clone(res.Names), nil
}

// List queues a module declaration list and returns an opaque handle readable
// on the committed [*BatchResult].
func (tx *Tx) List(ctx context.Context, module string) (ListRef, error) {
	res, err := tx.exec(ctx, Request{Kind: KindList, Module: module})
	if err != nil {
		return ListRef{}, err
	}
	idx := len(tx.res.lists)
	tx.res.lists = append(tx.res.lists, res.Names)
	return ListRef{batchID: tx.batchID, index: idx}, nil
}

// Lookup queues a declaration lookup and returns an opaque handle readable on
// the committed [*BatchResult].
func (tx *Tx) Lookup(ctx context.Context, module, name string) (DeclRef, error) {
	res, err := tx.exec(ctx, Request{Kind: KindLookup, Module: module, Name: name})
	if err != nil {
		return DeclRef{}, err
	}
	idx := len(tx.res.decls)
	tx.res.decls = append(tx.res.decls, declEntry{module: module, decl: res.Declaration})
	return DeclRef{batchID: tx.batchID, index: idx}, nil
}

// Summarize queues declaration summaries and returns an opaque handle readable
// on the committed [*BatchResult].
func (tx *Tx) Summarize(ctx context.Context, module string, names ...string) (SummaryRef, error) {
	copied := slices.Clone(names)
	res, err := tx.exec(ctx, Request{Kind: KindSummary, Module: module, Names: copied})
	if err != nil {
		return SummaryRef{}, err
	}
	idx := len(tx.res.summaries)
	tx.res.summaries = append(tx.res.summaries, summaryEntry{module: module, rows: res.Summaries})
	return SummaryRef{batchID: tx.batchID, index: idx}, nil
}

// Inspect queues full declaration inspections and returns an opaque handle
// readable on the committed [*BatchResult].
func (tx *Tx) Inspect(ctx context.Context, module string, names ...string) (InspectRef, error) {
	copied := slices.Clone(names)
	res, err := tx.exec(ctx, Request{Kind: KindInspect, Module: module, Names: copied})
	if err != nil {
		return InspectRef{}, err
	}
	idx := len(tx.res.inspections)
	tx.res.inspections = append(tx.res.inspections, inspectEntry{
		module:    module,
		requested: copied,
		rows:      res.Inspections,
	})
	return InspectRef{batchID: tx.batchID, index: idx}, nil
}

func finalizeInspections(rows []environment.Inspection, requested []string) error {
	if len(requested) > 0 && len(rows) != len(requested) {
		return fmt.Errorf("got %d inspections for %d declarations", len(rows), len(requested))
	}
	for i := range rows {
		r := &rows[i]
		if len(requested) > 0 && r.Name != requested[i] {
			return fmt.Errorf("unexpected inspection name %q, want %q", r.Name, requested[i])
		}
		if r.Name == "" || r.Module == "" || r.Kind == "" || r.Type == "" || r.Axioms == nil {
			return fmt.Errorf("incomplete inspection for %q", r.Name)
		}
		r.NormalizedType = environment.NormalizeType(r.Type)
		if len(r.TypeExpr) > 0 {
			canon, err := environment.CanonicalTypeHash(r.Universes, r.TypeExpr)
			if err != nil {
				return fmt.Errorf("canonical type hash for %s: %w", r.Name, err)
			}
			exact, err := environment.ExactTypeHash(r.Universes, r.TypeExpr)
			if err != nil {
				return fmt.Errorf("exact type hash for %s: %w", r.Name, err)
			}
			r.CanonicalTypeHash = canon
			r.ExactTypeHash = exact
		}
	}
	return nil
}

// Source returns the local module file and digest of all tracked Lean sources.
// Both are empty without checked source inputs.
func (r *BatchResult) Source(module string) (file, digest string) {
	if !r.Committed() || r.sources == nil {
		return "", ""
	}
	file, _ = r.sources.findLeanSource("", strings.ReplaceAll(module, ".", "/"))
	return file, fmt.Sprintf("%x", r.sources.srcDigest)
}
