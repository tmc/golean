package mcp

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/tmc/golean/editor"
	"github.com/tmc/golean/exp/internal/batchinspect"
	"github.com/tmc/golean/exp/internal/leanindex"
	"github.com/tmc/golean/exp/proofstate"
	"github.com/tmc/golean/exp/search"
	"github.com/tmc/golean/exp/synthesis"
	"github.com/tmc/golean/toolchain"
)

// Default resource bounds applied when Config fields are zero.
const (
	DefaultMaxSessions     = 4
	DefaultMaxStates       = 256
	DefaultMaxHeartbeats   = proofstate.DefaultMaxHeartbeats
	DefaultTimeout         = 30 * time.Second
	DefaultMaxTimeout      = 5 * time.Minute
	DefaultMaxOutputBytes  = 1 << 20
	DefaultMaxRequestBytes = 4 << 20
)

// Config configures a [Server]. Root is required.
type Config struct {
	// Root is the explicit trusted local workspace root directory.
	// NewServer refuses to start if Root is empty or does not exist as a directory.
	Root string

	// MaxSessions caps the total number of concurrently open Lean subprocess
	// sessions (proofstate, editor, and synthesis checker combined).
	MaxSessions int

	// MaxStates caps the total number of live proofstate handles across all
	// pooled proofstate sessions.
	MaxStates int

	// MaxHeartbeats caps the per-call Lean heartbeat budget.
	MaxHeartbeats uint64

	// DefaultTimeout bounds each tool call when no per-call timeout_ms is given.
	DefaultTimeout time.Duration

	// MaxTimeout is the hard upper bound on per-call timeout_ms overrides.
	MaxTimeout time.Duration

	// MaxOutputBytes bounds the serialized JSON payload of each tool call result.
	MaxOutputBytes int

	// MaxRequestBytes bounds the byte length of each incoming JSON-RPC request line.
	MaxRequestBytes int

	// UseCache enables compiled worker caching in proofstate.Open.
	UseCache bool

	// Stderr receives diagnostic log lines. It never defaults to stdout.
	Stderr io.Writer
}

type managedProofSession struct {
	id      string
	key     string
	dir     string
	modules []string
	options map[string]string
	ctx     context.Context
	cancel  context.CancelFunc
	sess    *proofstate.Session
	handles map[proofstate.StateID]struct{}
}

type managedEditorSession struct {
	mu          sync.Mutex
	path        string
	sess        *editor.Session
	cancel      context.CancelFunc
	lastVersion int
}

type managedChecker struct {
	key     string
	dir     string
	modules []string
	checker *synthesis.Checker
	cancel  context.CancelFunc
}

type cachedSearchIndex struct {
	dir        string
	modules    []string
	buildSHA   string
	sourcesSHA string
	leanIdx    *leanindex.Index
	idx        *search.Index
}

// Server implements a stdlib-only MCP stdio JSON-RPC 2.0 server backed by
// GoLean's editor, proofstate, search, synthesis, prooftrace, and challenge
// services. Call [Server.Close] to stop all open Lean worker processes.
type Server struct {
	cfg     Config
	root    string // canonical symlink-resolved Root
	baseCtx context.Context
	cancel  context.CancelFunc
	writeMu sync.Mutex

	mu              sync.Mutex
	closed          bool
	nextSessionSeq  uint64
	pendingSessions int
	pendingStates   int

	proofSessions  map[string]*managedProofSession // key -> session
	proofByID      map[string]*managedProofSession // session_id -> session
	stateToSession map[proofstate.StateID]*managedProofSession
	retiredStates  map[proofstate.StateID]struct{}

	editorSessions map[string]*managedEditorSession // canonical file path -> session
	checkers       map[string]*managedChecker       // key -> checker
	searchCache    map[string]*cachedSearchIndex    // key -> cached search index
}

// NewServer validates cfg and initializes a Server rooted at cfg.Root.
func NewServer(cfg Config) (*Server, error) {
	if strings.TrimSpace(cfg.Root) == "" {
		return nil, errors.New("mcp: explicit trusted workspace root is required")
	}
	absRoot, err := filepath.Abs(cfg.Root)
	if err != nil {
		return nil, fmt.Errorf("mcp: resolve workspace root: %w", err)
	}
	realRoot, err := filepath.EvalSymlinks(absRoot)
	if err != nil {
		return nil, fmt.Errorf("mcp: resolve workspace root symlinks: %w", err)
	}
	info, err := os.Stat(realRoot)
	if err != nil {
		return nil, fmt.Errorf("mcp: stat workspace root: %w", err)
	}
	if !info.IsDir() {
		return nil, fmt.Errorf("mcp: workspace root %q is not a directory", cfg.Root)
	}

	if cfg.MaxSessions <= 0 {
		cfg.MaxSessions = DefaultMaxSessions
	}
	if cfg.MaxStates <= 0 {
		cfg.MaxStates = DefaultMaxStates
	}
	if cfg.MaxHeartbeats == 0 {
		cfg.MaxHeartbeats = DefaultMaxHeartbeats
	}
	if cfg.DefaultTimeout <= 0 {
		cfg.DefaultTimeout = DefaultTimeout
	}
	if cfg.MaxTimeout <= 0 {
		cfg.MaxTimeout = max(DefaultMaxTimeout, cfg.DefaultTimeout)
	}
	if cfg.DefaultTimeout > cfg.MaxTimeout {
		cfg.DefaultTimeout = cfg.MaxTimeout
	}
	if cfg.MaxOutputBytes <= 0 {
		cfg.MaxOutputBytes = DefaultMaxOutputBytes
	}
	if cfg.MaxRequestBytes <= 0 {
		cfg.MaxRequestBytes = max(DefaultMaxRequestBytes, cfg.MaxOutputBytes)
	}
	if cfg.Stderr == nil {
		cfg.Stderr = io.Discard
	}
	cfg.Root = realRoot

	baseCtx, cancel := context.WithCancel(context.Background())
	return &Server{
		cfg:            cfg,
		root:           realRoot,
		baseCtx:        baseCtx,
		cancel:         cancel,
		proofSessions:  make(map[string]*managedProofSession),
		proofByID:      make(map[string]*managedProofSession),
		stateToSession: make(map[proofstate.StateID]*managedProofSession),
		retiredStates:  make(map[proofstate.StateID]struct{}),
		editorSessions: make(map[string]*managedEditorSession),
		checkers:       make(map[string]*managedChecker),
		searchCache:    make(map[string]*cachedSearchIndex),
	}, nil
}

// Root returns the canonical symlink-resolved workspace root directory.
func (s *Server) Root() string {
	return s.root
}

// Config returns the effective Server configuration with defaults applied.
func (s *Server) Config() Config {
	return s.cfg
}

// Close stops all open editor, proofstate, and synthesis checker subprocesses
// and releases server resources. Close is idempotent.
func (s *Server) Close() error {
	s.mu.Lock()
	if s.closed {
		s.mu.Unlock()
		return nil
	}
	s.closed = true
	s.cancel()

	proofList := make([]*managedProofSession, 0, len(s.proofSessions))
	for _, ps := range s.proofSessions {
		proofList = append(proofList, ps)
		for id := range ps.handles {
			s.retiredStates[id] = struct{}{}
		}
	}
	clear(s.proofSessions)
	clear(s.proofByID)
	clear(s.stateToSession)

	editorList := make([]*managedEditorSession, 0, len(s.editorSessions))
	for _, ed := range s.editorSessions {
		editorList = append(editorList, ed)
	}
	clear(s.editorSessions)

	checkerList := make([]*managedChecker, 0, len(s.checkers))
	for _, ck := range s.checkers {
		checkerList = append(checkerList, ck)
	}
	clear(s.checkers)
	clear(s.searchCache)
	s.mu.Unlock()

	var errs []error
	for _, ps := range proofList {
		ps.cancel()
		if err := ps.sess.Close(); err != nil {
			errs = append(errs, err)
		}
	}
	for _, ed := range editorList {
		ed.cancel()
		if err := ed.sess.Close(); err != nil {
			errs = append(errs, err)
		}
	}
	for _, ck := range checkerList {
		ck.cancel()
		if err := ck.checker.Close(); err != nil {
			errs = append(errs, err)
		}
	}
	return errors.Join(errs...)
}

func (s *Server) logf(format string, args ...any) {
	if s.cfg.Stderr == nil {
		return
	}
	_, _ = fmt.Fprintf(s.cfg.Stderr, "golean-mcp: "+format+"\n", args...)
}

// Serve reads newline-delimited JSON-RPC 2.0 messages from r and writes
// responses to w until EOF or ctx cancellation. Diagnostic messages are only
// ever written to Config.Stderr, never to w.
func (s *Server) Serve(ctx context.Context, r io.Reader, w io.Writer) error {
	br := bufio.NewReaderSize(r, 64<<10)
	for {
		if err := ctx.Err(); err != nil {
			return err
		}
		line, err := readLineLimited(br, s.cfg.MaxRequestBytes)
		if err != nil {
			if errors.Is(err, io.EOF) {
				return nil
			}
			if errors.Is(err, errRequestTooLarge) {
				resp := Response{
					JSONRPC: "2.0",
					ID:      json.RawMessage("null"),
					Error: &RPCError{
						Code:    CodeInvalidRequest,
						Message: err.Error(),
					},
				}
				if werr := s.writeResponse(w, resp); werr != nil {
					return werr
				}
				continue
			}
			return fmt.Errorf("read json-rpc request: %w", err)
		}
		if len(bytes.TrimSpace(line)) == 0 {
			continue
		}
		resp, send := s.HandleMessage(ctx, line)
		if !send {
			continue
		}
		if err := s.writeResponse(w, resp); err != nil {
			return err
		}
	}
}

func (s *Server) writeResponse(w io.Writer, resp Response) error {
	b, err := json.Marshal(resp)
	if err != nil {
		return fmt.Errorf("marshal json-rpc response: %w", err)
	}
	b = append(b, '\n')
	s.writeMu.Lock()
	defer s.writeMu.Unlock()
	if _, err := w.Write(b); err != nil {
		return fmt.Errorf("write json-rpc response: %w", err)
	}
	return nil
}

// HandleMessage decodes and dispatches one JSON-RPC 2.0 message.
// The boolean return is false for notifications that require no response.
func (s *Server) HandleMessage(ctx context.Context, raw []byte) (Response, bool) {
	var req Request
	if err := json.Unmarshal(raw, &req); err != nil {
		return Response{
			JSONRPC: "2.0",
			ID:      json.RawMessage("null"),
			Error: &RPCError{
				Code:    CodeParseError,
				Message: fmt.Sprintf("parse error: %v", err),
			},
		}, true
	}
	if req.JSONRPC != "2.0" || req.Method == "" {
		return Response{
			JSONRPC: "2.0",
			ID:      normalizeID(req.ID),
			Error: &RPCError{
				Code:    CodeInvalidRequest,
				Message: "invalid json-rpc 2.0 request",
			},
		}, true
	}
	isNotification := isNullOrEmptyID(req.ID)
	resp, hasResp := s.dispatch(ctx, req, isNotification)
	if isNotification || !hasResp {
		return Response{}, false
	}
	resp.JSONRPC = "2.0"
	resp.ID = normalizeID(req.ID)
	return resp, true
}

func (s *Server) dispatch(ctx context.Context, req Request, isNotification bool) (Response, bool) {
	switch req.Method {
	case "initialize":
		var params InitializeParams
		if len(bytes.TrimSpace(req.Params)) > 0 {
			if err := json.Unmarshal(req.Params, &params); err != nil {
				return Response{Error: &RPCError{Code: CodeInvalidParams, Message: fmt.Sprintf("invalid initialize params: %v", err)}}, true
			}
		}
		return Response{
			Result: InitializeResult{
				ProtocolVersion: ProtocolVersion,
				Capabilities: ServerCapabilities{
					Tools: &ToolsCapability{},
				},
				ServerInfo: ServerInfo{
					Name:    ServerName,
					Version: ServerVersion,
				},
			},
		}, true

	case "notifications/initialized":
		return Response{}, false

	case "ping":
		return Response{Result: map[string]any{}}, true

	case "tools/list":
		return Response{Result: ToolsListResult{Tools: s.toolDefs()}}, true

	case "tools/call":
		var params CallToolParams
		if err := decodeStrictJSON(req.Params, &params); err != nil {
			return Response{Error: &RPCError{Code: CodeInvalidParams, Message: err.Error()}}, true
		}
		if params.Name == "" {
			return Response{Error: &RPCError{Code: CodeInvalidParams, Message: "missing tool name"}}, true
		}
		res, rpcErr := s.callTool(ctx, params)
		if rpcErr != nil {
			return Response{Error: rpcErr}, true
		}
		return Response{Result: res}, true

	default:
		if isNotification && strings.HasPrefix(req.Method, "notifications/") {
			return Response{}, false
		}
		return Response{
			Error: &RPCError{
				Code:    CodeMethodNotFound,
				Message: fmt.Sprintf("method not found: %s", req.Method),
			},
		}, true
	}
}

func (s *Server) packageToolResult(kind EvidenceKind, payload map[string]any, isErr bool) CallToolResult {
	if payload == nil {
		payload = map[string]any{}
	}
	if _, ok := payload["evidence_kind"]; !ok {
		payload["evidence_kind"] = string(kind)
	}
	if _, ok := payload["kernel_verified"]; !ok {
		payload["kernel_verified"] = false
	}

	raw, err := json.Marshal(payload)
	if err != nil {
		fallback := map[string]any{
			"evidence_kind":   string(kind),
			"kernel_verified": false,
			"error":           fmt.Sprintf("marshal tool result: %v", err),
		}
		b, _ := json.Marshal(fallback)
		return CallToolResult{
			Content:           []ContentBlock{{Type: "text", Text: string(b)}},
			StructuredContent: fallback,
			IsError:           true,
		}
	}

	if len(raw) <= s.cfg.MaxOutputBytes {
		return CallToolResult{
			Content:           []ContentBlock{{Type: "text", Text: string(raw)}},
			StructuredContent: payload,
			IsError:           isErr,
		}
	}

	// Output exceeds MaxOutputBytes: reject/truncate cleanly with explicit metadata.
	bounded := map[string]any{
		"evidence_kind":    string(kind),
		"kernel_verified":  false,
		"truncated":        true,
		"original_bytes":   len(raw),
		"max_output_bytes": s.cfg.MaxOutputBytes,
		"error":            fmt.Sprintf("tool output exceeds max_output_bytes (%d > %d)", len(raw), s.cfg.MaxOutputBytes),
	}
	boundedRaw, _ := json.Marshal(bounded)
	if len(boundedRaw) > s.cfg.MaxOutputBytes {
		minimal := map[string]any{
			"evidence_kind": string(kind),
			"truncated":     true,
		}
		bounded = minimal
		boundedRaw, _ = json.Marshal(minimal)
	}
	return CallToolResult{
		Content:           []ContentBlock{{Type: "text", Text: string(boundedRaw)}},
		StructuredContent: bounded,
		IsError:           true,
	}
}

func (s *Server) toolError(kind EvidenceKind, err error) CallToolResult {
	return s.packageToolResult(kind, map[string]any{
		"evidence_kind":   string(kind),
		"kernel_verified": false,
		"error":           err.Error(),
	}, true)
}

func (s *Server) callContext(ctx context.Context, timeoutMS int) (context.Context, context.CancelFunc, time.Duration) {
	dur := s.cfg.DefaultTimeout
	if timeoutMS > 0 {
		requested := time.Duration(timeoutMS) * time.Millisecond
		if requested > s.cfg.MaxTimeout {
			dur = s.cfg.MaxTimeout
		} else {
			dur = requested
		}
	}
	if dl, ok := ctx.Deadline(); ok {
		if rem := time.Until(dl); rem < dur {
			dur = max(rem, 0)
		}
	}
	callCtx, cancel := context.WithTimeout(ctx, dur)
	return callCtx, cancel, dur
}

func (s *Server) capHeartbeats(requested uint64) uint64 {
	if requested == 0 || requested > s.cfg.MaxHeartbeats {
		return s.cfg.MaxHeartbeats
	}
	return requested
}

// Path containment helpers.

func isWithinRoot(realRoot, target string) bool {
	rel, err := filepath.Rel(realRoot, target)
	if err != nil {
		return false
	}
	if rel == "." {
		return true
	}
	return rel != ".." && !strings.HasPrefix(rel, ".."+string(filepath.Separator))
}

func (s *Server) resolvePath(raw string, mustExist, wantDir bool) (string, error) {
	if strings.ContainsRune(raw, 0) {
		return "", errors.New("path contains NUL byte")
	}
	var cand string
	if strings.TrimSpace(raw) == "" {
		if !wantDir {
			return "", errors.New("path is required")
		}
		cand = s.root
	} else if filepath.IsAbs(raw) {
		cand = filepath.Clean(raw)
	} else {
		cand = filepath.Join(s.root, raw)
	}

	real, err := filepath.EvalSymlinks(cand)
	if err == nil {
		if !isWithinRoot(s.root, real) {
			return "", fmt.Errorf("path %q escapes trusted workspace root", raw)
		}
		info, serr := os.Stat(real)
		if serr != nil {
			return "", fmt.Errorf("stat path %q: %w", raw, serr)
		}
		if wantDir && !info.IsDir() {
			return "", fmt.Errorf("path %q is not a directory", raw)
		}
		if !wantDir && info.IsDir() {
			return "", fmt.Errorf("path %q is a directory, expected file", raw)
		}
		return real, nil
	}

	if !errors.Is(err, os.ErrNotExist) || mustExist {
		// If the non-existent path already clearly escapes syntactically, report escape.
		if !isWithinRoot(s.root, cand) {
			return "", fmt.Errorf("path %q escapes trusted workspace root", raw)
		}
		return "", fmt.Errorf("resolve path %q: %w", raw, err)
	}

	// Non-existent path allowed (e.g., virtual unsaved buffer in lean_check):
	// walk up to the deepest existing ancestor, resolve symlinks, verify
	// containment, and re-append clean relative components.
	var suffix []string
	cur := cand
	for {
		realAnc, aerr := filepath.EvalSymlinks(cur)
		if aerr == nil {
			if !isWithinRoot(s.root, realAnc) {
				return "", fmt.Errorf("path %q escapes trusted workspace root", raw)
			}
			slices.Reverse(suffix)
			full := realAnc
			for _, seg := range suffix {
				if seg == "" || seg == "." || seg == ".." {
					return "", fmt.Errorf("path %q contains invalid component %q", raw, seg)
				}
				full = filepath.Join(full, seg)
			}
			if !isWithinRoot(s.root, full) {
				return "", fmt.Errorf("path %q escapes trusted workspace root", raw)
			}
			return full, nil
		}
		if !errors.Is(aerr, os.ErrNotExist) {
			return "", fmt.Errorf("resolve path %q: %w", raw, aerr)
		}
		parent := filepath.Dir(cur)
		if parent == cur {
			return "", fmt.Errorf("path %q escapes trusted workspace root", raw)
		}
		suffix = append(suffix, filepath.Base(cur))
		cur = parent
	}
}

func (s *Server) resolveProjectDir(raw string) (string, error) {
	dir, err := s.resolvePath(raw, true, true)
	if err != nil {
		return "", err
	}
	found, err := toolchain.Find(dir)
	if err != nil {
		return "", fmt.Errorf("find Lean project in %q: %w", raw, err)
	}
	realFound, err := filepath.EvalSymlinks(found)
	if err != nil {
		return "", fmt.Errorf("resolve Lean project root: %w", err)
	}
	if !isWithinRoot(s.root, realFound) {
		return "", fmt.Errorf("Lean project root for %q escapes trusted workspace root", raw)
	}
	return realFound, nil
}

func (s *Server) relPath(abs string) string {
	rel, err := filepath.Rel(s.root, abs)
	if err != nil {
		return abs
	}
	return filepath.ToSlash(rel)
}

// Session & state capacity helpers.

func (s *Server) liveSessionCountLocked() int {
	return len(s.proofSessions) + len(s.editorSessions) + len(s.checkers) + s.pendingSessions
}

func (s *Server) liveStateCountLocked() int {
	return len(s.stateToSession) + s.pendingStates
}

func (s *Server) reserveSessionLocked() error {
	if s.closed {
		return errors.New("server is closed")
	}
	if s.liveSessionCountLocked() >= s.cfg.MaxSessions {
		return fmt.Errorf("session limit reached (max_sessions=%d); release or close an existing session", s.cfg.MaxSessions)
	}
	s.pendingSessions++
	return nil
}

func (s *Server) reserveStatesLocked(n int) error {
	if s.closed {
		return errors.New("server is closed")
	}
	if s.liveStateCountLocked()+n > s.cfg.MaxStates {
		return fmt.Errorf("live state limit reached (max_states=%d); release unused state handles", s.cfg.MaxStates)
	}
	s.pendingStates += n
	return nil
}

func proofSessionKey(dir string, modules []string, options map[string]string) string {
	var b strings.Builder
	b.WriteString(dir)
	b.WriteByte('|')
	b.WriteString(strings.Join(modules, ","))
	b.WriteByte('|')
	if len(options) > 0 {
		keys := make([]string, 0, len(options))
		for k := range options {
			keys = append(keys, k)
		}
		slices.Sort(keys)
		for i, k := range keys {
			if i > 0 {
				b.WriteByte(';')
			}
			b.WriteString(k)
			b.WriteByte('=')
			b.WriteString(options[k])
		}
	}
	return b.String()
}

func (s *Server) getOrOpenProofSession(ctx context.Context, projDir string, requestedMods []string, options map[string]string, sourceVersion string) (*managedProofSession, error) {
	resolvedMods, _, _, err := batchinspect.Snapshot(ctx, projDir, requestedMods)
	if err != nil {
		return nil, fmt.Errorf("snapshot project modules: %w", err)
	}
	key := proofSessionKey(projDir, resolvedMods, options)

	s.mu.Lock()
	if s.closed {
		s.mu.Unlock()
		return nil, errors.New("server is closed")
	}
	if existing, ok := s.proofSessions[key]; ok {
		s.mu.Unlock()
		return existing, nil
	}
	if err := s.reserveSessionLocked(); err != nil {
		s.mu.Unlock()
		return nil, err
	}
	s.mu.Unlock()

	openOpts := proofstate.OpenOptions{
		Modules:       resolvedMods,
		Options:       options,
		SourceVersion: sourceVersion,
		UseCache:      s.cfg.UseCache,
		Budget: proofstate.Budget{
			MaxHeartbeats:  s.cfg.MaxHeartbeats,
			Timeout:        s.cfg.DefaultTimeout,
			MaxStates:      s.cfg.MaxStates,
			MaxOutputBytes: max(s.cfg.MaxOutputBytes*4, 4<<20),
		},
	}
	sess, err := proofstate.Open(ctx, projDir, openOpts)

	s.mu.Lock()
	s.pendingSessions--
	if err != nil {
		s.mu.Unlock()
		return nil, fmt.Errorf("open proofstate session: %w", err)
	}
	if s.closed {
		s.mu.Unlock()
		_ = sess.Close()
		return nil, errors.New("server is closed")
	}
	if existing, ok := s.proofSessions[key]; ok {
		s.mu.Unlock()
		_ = sess.Close()
		return existing, nil
	}
	s.nextSessionSeq++
	sessCtx, sessCancel := context.WithCancel(s.baseCtx)
	ms := &managedProofSession{
		id:      "ps-sess-" + strconv.FormatUint(s.nextSessionSeq, 10),
		key:     key,
		dir:     projDir,
		modules: resolvedMods,
		options: options,
		ctx:     sessCtx,
		cancel:  sessCancel,
		sess:    sess,
		handles: make(map[proofstate.StateID]struct{}),
	}
	s.proofSessions[key] = ms
	s.proofByID[ms.id] = ms
	s.mu.Unlock()
	return ms, nil
}

func (s *Server) dropProofSession(target *managedProofSession) {
	if target == nil {
		return
	}
	s.mu.Lock()
	cur, ok := s.proofSessions[target.key]
	if ok && cur == target {
		delete(s.proofSessions, target.key)
		delete(s.proofByID, target.id)
		for h := range target.handles {
			delete(s.stateToSession, h)
			s.retiredStates[h] = struct{}{}
		}
		clear(target.handles)
	} else {
		cur = nil
	}
	s.mu.Unlock()
	if cur != nil {
		cur.cancel()
		_ = cur.sess.Close()
	}
}

func (s *Server) lookupStateSession(id proofstate.StateID) (*managedProofSession, error) {
	if id == "" {
		return nil, errors.New("state_id is required")
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return nil, errors.New("server is closed")
	}
	if ms, ok := s.stateToSession[id]; ok {
		return ms, nil
	}
	if _, retired := s.retiredStates[id]; retired {
		return nil, fmt.Errorf("state %q: %w", id, proofstate.ErrStaleState)
	}
	return nil, fmt.Errorf("state %q: %w", id, proofstate.ErrInvalidHandle)
}

func (s *Server) getOrOpenEditorSession(ctx context.Context, file string) (*managedEditorSession, error) {
	s.mu.Lock()
	if s.closed {
		s.mu.Unlock()
		return nil, errors.New("server is closed")
	}
	if existing, ok := s.editorSessions[file]; ok {
		s.mu.Unlock()
		return existing, nil
	}
	if err := s.reserveSessionLocked(); err != nil {
		s.mu.Unlock()
		return nil, err
	}
	s.mu.Unlock()

	sessCtx, sessCancel := context.WithCancel(s.baseCtx)
	stop := context.AfterFunc(ctx, sessCancel)
	ed, err := editor.Open(sessCtx, file)
	timedOut := !stop()
	if timedOut {
		if ed != nil {
			_ = ed.Close()
		}
		if err == nil {
			err = ctx.Err()
		}
	}

	s.mu.Lock()
	s.pendingSessions--
	if err != nil {
		s.mu.Unlock()
		sessCancel()
		return nil, fmt.Errorf("open editor session: %w", err)
	}
	if s.closed {
		s.mu.Unlock()
		sessCancel()
		_ = ed.Close()
		return nil, errors.New("server is closed")
	}
	if existing, ok := s.editorSessions[file]; ok {
		s.mu.Unlock()
		sessCancel()
		_ = ed.Close()
		return existing, nil
	}
	me := &managedEditorSession{
		path:   file,
		sess:   ed,
		cancel: sessCancel,
	}
	s.editorSessions[file] = me
	s.mu.Unlock()
	return me, nil
}

func (s *Server) dropEditorSession(file string, target *managedEditorSession) {
	s.mu.Lock()
	cur, ok := s.editorSessions[file]
	if ok && (target == nil || cur == target) {
		delete(s.editorSessions, file)
	} else {
		cur = nil
	}
	s.mu.Unlock()
	if cur != nil {
		cur.cancel()
		_ = cur.sess.Close()
	}
}

func (s *Server) getOrOpenChecker(ctx context.Context, projDir string, requestedMods []string) (*managedChecker, error) {
	resolvedMods, _, _, err := batchinspect.Snapshot(ctx, projDir, requestedMods)
	if err != nil {
		return nil, fmt.Errorf("snapshot project modules: %w", err)
	}
	key := projDir + "|" + strings.Join(resolvedMods, ",")

	s.mu.Lock()
	if s.closed {
		s.mu.Unlock()
		return nil, errors.New("server is closed")
	}
	if existing, ok := s.checkers[key]; ok {
		s.mu.Unlock()
		return existing, nil
	}
	if err := s.reserveSessionLocked(); err != nil {
		s.mu.Unlock()
		return nil, err
	}
	s.mu.Unlock()

	sessCtx, sessCancel := context.WithCancel(s.baseCtx)
	stop := context.AfterFunc(ctx, sessCancel)
	ck, err := synthesis.Open(sessCtx, projDir, resolvedMods)
	timedOut := !stop()
	if timedOut {
		if ck != nil {
			_ = ck.Close()
		}
		if err == nil {
			err = ctx.Err()
		}
	}

	s.mu.Lock()
	s.pendingSessions--
	if err != nil {
		s.mu.Unlock()
		sessCancel()
		return nil, fmt.Errorf("open synthesis checker: %w", err)
	}
	if s.closed {
		s.mu.Unlock()
		sessCancel()
		_ = ck.Close()
		return nil, errors.New("server is closed")
	}
	if existing, ok := s.checkers[key]; ok {
		s.mu.Unlock()
		sessCancel()
		_ = ck.Close()
		return existing, nil
	}
	mc := &managedChecker{
		key:     key,
		dir:     projDir,
		modules: resolvedMods,
		checker: ck,
		cancel:  sessCancel,
	}
	s.checkers[key] = mc
	s.mu.Unlock()
	return mc, nil
}

func (s *Server) dropChecker(key string, target *managedChecker) {
	s.mu.Lock()
	cur, ok := s.checkers[key]
	if ok && (target == nil || cur == target) {
		delete(s.checkers, key)
	} else {
		cur = nil
	}
	s.mu.Unlock()
	if cur != nil {
		cur.cancel()
		_ = cur.checker.Close()
	}
}

func (s *Server) getSearchIndex(ctx context.Context, projDir string, requestedMods []string) (*cachedSearchIndex, bool, error) {
	mods, buildSHA, srcSHA, err := batchinspect.Snapshot(ctx, projDir, requestedMods)
	if err != nil {
		return nil, false, fmt.Errorf("snapshot project modules: %w", err)
	}
	key := projDir + "|" + strings.Join(mods, ",")

	s.mu.Lock()
	if cached, ok := s.searchCache[key]; ok && cached.buildSHA == buildSHA && cached.sourcesSHA == srcSHA {
		s.mu.Unlock()
		return cached, true, nil
	}
	s.mu.Unlock()

	leanIdx, err := leanindex.Capture(ctx, projDir, mods)
	if err != nil {
		return nil, false, fmt.Errorf("capture lean index: %w", err)
	}
	built := search.Build(leanIdx, nil)
	entry := &cachedSearchIndex{
		dir:        projDir,
		modules:    mods,
		buildSHA:   buildSHA,
		sourcesSHA: srcSHA,
		leanIdx:    leanIdx,
		idx:        built,
	}
	s.mu.Lock()
	if !s.closed {
		s.searchCache[key] = entry
	}
	s.mu.Unlock()
	return entry, false, nil
}
