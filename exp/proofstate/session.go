package proofstate

import (
	"bufio"
	"bytes"
	"context"
	"crypto/rand"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"maps"
	"os"
	"os/exec"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/tmc/golean/exp/internal/batchinspect"
	"github.com/tmc/golean/exp/synthesis"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

type handleMeta struct {
	workerID    uint64
	parent      StateID
	tactic      string
	script      []string
	depth       int
	headerSrc   string
	stmt        string
	statementID string
	goals       []Goal
	complete    bool
	hasSorry    bool
}

type stderrBuffer struct {
	mu  sync.Mutex
	buf bytes.Buffer
}

func (b *stderrBuffer) Write(p []byte) (int, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	if b.buf.Len() < 64<<10 {
		b.buf.Write(p[:min(len(p), (64<<10)-b.buf.Len())])
	}
	return len(p), nil
}

func (b *stderrBuffer) String() string {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.buf.String()
}

// Session manages a persistent Lean 4 tactic worker bound to one project
// snapshot. All methods serialize safely across goroutines. Call Close to
// stop the worker and clean up temporary resources.
type Session struct {
	mu           sync.Mutex
	root         string
	tc           toolchain.Toolchain
	opts         OpenOptions
	budget       Budget
	binding      Binding
	sessionTag   string
	gen          uint64
	nextSeq      uint64
	handles      map[StateID]*handleMeta
	retired      map[StateID]struct{}
	dir          string
	cmd          *exec.Cmd
	workerCancel context.CancelFunc
	in           io.WriteCloser
	out          *bufio.Reader
	outRaw       io.ReadCloser
	stderr       *stderrBuffer
	checker      *synthesis.Checker
	closed       bool
	invalidated  bool
	workerDead   bool
}

// Open starts a persistent Lean 4 Elab.Tactic.SavedState worker for the Lean
// project containing dir. Only open trusted local workspaces; see the package
// documentation for the trust boundary.
func Open(ctx context.Context, dir string, opts OpenOptions) (*Session, error) {
	root, err := toolchain.Find(dir)
	if err != nil {
		return nil, fmt.Errorf("find Lean project: %w", err)
	}
	var tc toolchain.Toolchain
	if opts.Toolchain != nil {
		tc = *opts.Toolchain
	} else {
		tc, err = toolchain.Subprocess(ctx, root)
		if err != nil {
			return nil, fmt.Errorf("select Lean toolchain: %w", err)
		}
	}
	if err := lake.Check(ctx, tc, root); err != nil {
		return nil, fmt.Errorf("check lake environment: %w", err)
	}
	mods, buildSHA, srcSHA, err := batchinspect.Snapshot(ctx, root, opts.Modules)
	if err != nil {
		return nil, fmt.Errorf("snapshot project inputs: %w", err)
	}
	tmp, err := os.MkdirTemp("", "golean-proofstate-")
	if err != nil {
		return nil, fmt.Errorf("create proofstate temp dir: %w", err)
	}

	optCopy := cloneMap(opts.Options)
	s := &Session{
		root:   root,
		tc:     tc,
		opts:   cloneOpenOptions(opts),
		budget: mergeBudget(DefaultBudget(), opts.Budget),
		binding: Binding{
			Toolchain:     tc.Identity(),
			BuildSHA256:   buildSHA,
			SourcesSHA256: srcSHA,
			Modules:       mods,
			Options:       optCopy,
			SourceVersion: opts.SourceVersion,
		},
		sessionTag: shortTag(),
		gen:        1,
		handles:    make(map[StateID]*handleMeta),
		retired:    make(map[StateID]struct{}),
		dir:        tmp,
	}
	if err := s.startWorkerLocked(ctx); err != nil {
		s.Close()
		return nil, err
	}
	return s, nil
}

func shortTag() string {
	t := rand.Text()
	if len(t) > 12 {
		return t[:12]
	}
	return t
}

func cloneMap(m map[string]string) map[string]string {
	if len(m) == 0 {
		return nil
	}
	return maps.Clone(m)
}

func cloneOpenOptions(o OpenOptions) OpenOptions {
	out := o
	out.Modules = slices.Clone(o.Modules)
	out.Options = cloneMap(o.Options)
	if o.Toolchain != nil {
		tc := *o.Toolchain
		out.Toolchain = &tc
	}
	return out
}

func cloneBinding(b Binding) Binding {
	out := b
	out.Modules = slices.Clone(b.Modules)
	out.Options = cloneMap(b.Options)
	return out
}

func cloneGoals(gs []Goal) []Goal {
	if gs == nil {
		return []Goal{}
	}
	out := make([]Goal, len(gs))
	for i, g := range gs {
		out[i] = g
		if g.Hyps != nil {
			out[i].Hyps = make([]Hypothesis, len(g.Hyps))
			for j, h := range g.Hyps {
				out[i].Hyps[j] = h
				if h.Value != nil {
					v := *h.Value
					out[i].Hyps[j].Value = &v
				}
			}
		} else {
			out[i].Hyps = []Hypothesis{}
		}
		out[i].MVars = slices.Clone(g.MVars)
	}
	return out
}

// Binding returns a copy of the project binding for this session.
func (s *Session) Binding() Binding {
	s.mu.Lock()
	defer s.mu.Unlock()
	return cloneBinding(s.binding)
}

// CheckFreshness verifies that project build artifacts and Lean sources still
// match the session's Binding. If inputs changed, all handles are invalidated
// and ErrInputsChanged is returned.
func (s *Session) CheckFreshness(ctx context.Context) error {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return ErrSessionClosed
	}
	return s.checkFreshnessLocked(ctx)
}

func (s *Session) checkFreshnessLocked(ctx context.Context) error {
	if s.invalidated {
		return ErrInputsChanged
	}
	_, b, src, err := batchinspect.Snapshot(ctx, s.root, s.binding.Modules)
	if err != nil {
		if ctx.Err() != nil {
			return ctx.Err()
		}
		s.invalidateInputsLocked()
		return fmt.Errorf("%w: %v", ErrInputsChanged, err)
	}
	if b != s.binding.BuildSHA256 || src != s.binding.SourcesSHA256 {
		s.invalidateInputsLocked()
		return ErrInputsChanged
	}
	return ctx.Err()
}

func (s *Session) invalidateInputsLocked() {
	s.invalidated = true
	s.clearHandlesLocked()
	s.stopWorkerLocked()
	s.closeCheckerLocked()
}

func (s *Session) clearHandlesLocked() {
	clear(s.handles)
	clear(s.retired)
}

func (s *Session) closeCheckerLocked() {
	if s.checker != nil {
		_ = s.checker.Close()
		s.checker = nil
	}
}

func (s *Session) stopWorkerLocked() {
	s.workerDead = true
	if s.workerCancel != nil {
		s.workerCancel()
		s.workerCancel = nil
	}
	if s.cmd != nil {
		killProcessGroup(s.cmd)
	}
	if s.in != nil {
		_ = s.in.Close()
		s.in = nil
	}
	if s.outRaw != nil {
		_ = s.outRaw.Close()
		s.outRaw = nil
	}
	s.out = nil
	if s.cmd != nil {
		_ = s.cmd.Wait()
		s.cmd = nil
	}
}

type optionKV struct {
	Key   string `json:"key"`
	Value string `json:"value"`
}

func (s *Session) startWorkerLocked(ctx context.Context) error {
	args, err := workerArgs(ctx, s.tc, s.dir, s.opts.UseCache)
	if err != nil {
		return fmt.Errorf("prepare proofstate worker: %w", err)
	}
	workerCtx, workerCancel := context.WithCancel(context.Background())
	cmd := lake.Command(workerCtx, s.tc, s.root, args...)
	cmd.Env = append(cmd.Env, "LEAN_ABORT_ON_PANIC=1")
	isolateProcessGroup(cmd)
	cmd.Cancel = func() error { killProcessGroup(cmd); return nil }
	cmd.WaitDelay = time.Second
	stderr := &stderrBuffer{}
	cmd.Stderr = stderr

	in, err := cmd.StdinPipe()
	if err != nil {
		workerCancel()
		return fmt.Errorf("worker stdin pipe: %w", err)
	}
	outRaw, err := cmd.StdoutPipe()
	if err != nil {
		_ = in.Close()
		workerCancel()
		return fmt.Errorf("worker stdout pipe: %w", err)
	}
	if err := cmd.Start(); err != nil {
		_ = in.Close()
		_ = outRaw.Close()
		workerCancel()
		return fmt.Errorf("start proofstate worker: %w", err)
	}

	s.cmd = cmd
	s.workerCancel = workerCancel
	s.in = in
	s.outRaw = outRaw
	s.out = bufio.NewReaderSize(outRaw, 64<<10)
	s.stderr = stderr
	s.workerDead = false

	optList := make([]optionKV, 0, len(s.binding.Options))
	for k, v := range s.binding.Options {
		optList = append(optList, optionKV{Key: k, Value: v})
	}
	slices.SortFunc(optList, func(a, b optionKV) int { return strings.Compare(a.Key, b.Key) })

	if err := json.NewEncoder(s.in).Encode(struct {
		Modules []string   `json:"modules"`
		Options []optionKV `json:"options,omitempty"`
	}{
		Modules: s.binding.Modules,
		Options: optList,
	}); err != nil {
		s.stopWorkerLocked()
		return fmt.Errorf("send worker init: %w", err)
	}

	startCtx := ctx
	if _, ok := startCtx.Deadline(); !ok {
		var cancel context.CancelFunc
		startCtx, cancel = context.WithTimeout(startCtx, 3*time.Minute)
		defer cancel()
	}
	var pong struct {
		OK    bool   `json:"ok"`
		Error string `json:"error"`
	}
	if err := s.exchangeLocked(startCtx, s.budget.MaxOutputBytes, map[string]any{"cmd": "ping"}, &pong); err != nil {
		msg := strings.TrimSpace(stderr.String())
		if msg != "" {
			return fmt.Errorf("open proofstate worker: %w: %s", err, msg)
		}
		return fmt.Errorf("open proofstate worker: %w", err)
	}
	if !pong.OK {
		s.stopWorkerLocked()
		return fmt.Errorf("open proofstate worker: %s", pong.Error)
	}
	return s.checkFreshnessLocked(ctx)
}

func (s *Session) exchangeLocked(ctx context.Context, maxBytes int, payload map[string]any, dst any) error {
	if s.workerDead || s.cmd == nil {
		return ErrStaleState
	}
	if maxBytes <= 0 {
		maxBytes = s.budget.MaxOutputBytes
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	nonce := rand.Text()
	payload["nonce"] = nonce

	cmd := s.cmd
	done := make(chan struct{})
	canceled := make(chan struct{})
	stop := context.AfterFunc(ctx, func() {
		defer close(canceled)
		killProcessGroup(cmd)
	})

	encodeErr := json.NewEncoder(s.in).Encode(payload)
	var line []byte
	var readErr error
	if encodeErr == nil {
		line, readErr = readLineBounded(s.out, maxBytes)
	}

	close(done)
	if !stop() {
		<-canceled
		// Context expired or was cancelled: the worker was killed so a delayed
		// response can never leak into a subsequent call.
		s.clearHandlesLocked()
		s.stopWorkerLocked()
		return ctx.Err()
	}

	if encodeErr != nil {
		s.clearHandlesLocked()
		s.stopWorkerLocked()
		return fmt.Errorf("write worker request: %w", encodeErr)
	}
	if readErr != nil {
		s.clearHandlesLocked()
		s.stopWorkerLocked()
		if errors.Is(readErr, ErrBudgetExceeded) {
			return readErr
		}
		return fmt.Errorf("read worker response: %w", readErr)
	}

	body, ok := bytes.CutPrefix(line, []byte(nonce+" "))
	if !ok {
		s.clearHandlesLocked()
		s.stopWorkerLocked()
		return fmt.Errorf("unexpected worker response framing")
	}
	if err := json.Unmarshal(body, dst); err != nil {
		s.clearHandlesLocked()
		s.stopWorkerLocked()
		return fmt.Errorf("decode worker response: %w", err)
	}
	return nil
}

func readLineBounded(r *bufio.Reader, maxBytes int) ([]byte, error) {
	var buf []byte
	for {
		chunk, err := r.ReadSlice('\n')
		if len(buf)+len(chunk) > maxBytes {
			return nil, fmt.Errorf("worker response exceeds %d bytes: %w", maxBytes, ErrBudgetExceeded)
		}
		buf = append(buf, chunk...)
		if err == nil {
			return buf, nil
		}
		if errors.Is(err, bufio.ErrBufferFull) {
			continue
		}
		return nil, err
	}
}

func (s *Session) newStateIDLocked() StateID {
	s.nextSeq++
	return StateID(fmt.Sprintf("ps-%s-g%d-h%d", s.sessionTag, s.gen, s.nextSeq))
}

func (s *Session) lookupHandleLocked(id StateID) (*handleMeta, error) {
	if s.closed {
		return nil, ErrSessionClosed
	}
	if s.invalidated {
		return nil, ErrInputsChanged
	}
	if id == "" || !strings.HasPrefix(string(id), "ps-") {
		return nil, ErrInvalidHandle
	}
	if h, ok := s.handles[id]; ok {
		if s.workerDead {
			return nil, ErrStaleState
		}
		return h, nil
	}
	if _, retired := s.retired[id]; retired {
		return nil, ErrStaleState
	}
	prefix := "ps-" + s.sessionTag + "-"
	if strings.HasPrefix(string(id), prefix) {
		return nil, ErrStaleState
	}
	return nil, ErrInvalidHandle
}

func (s *Session) requestCtx(ctx context.Context, timeout time.Duration) (context.Context, context.CancelFunc, bool) {
	if timeout <= 0 {
		timeout = s.budget.Timeout
	}
	if timeout <= 0 {
		return ctx, func() {}, false
	}
	if dl, ok := ctx.Deadline(); ok && time.Until(dl) <= timeout {
		return ctx, func() {}, false
	}
	c, cancel := context.WithTimeout(ctx, timeout)
	return c, cancel, true
}

func (s *Session) mapRPCError(parentCtx context.Context, timedOutByBudget bool, err error) error {
	if err == nil {
		return nil
	}
	if timedOutByBudget && parentCtx.Err() == nil && errors.Is(err, context.DeadlineExceeded) {
		return fmt.Errorf("worker request timed out: %w", ErrBudgetExceeded)
	}
	return err
}

func (s *Session) makeStateLocked(id StateID, h *handleMeta) State {
	return State{
		ID:       id,
		Parent:   h.parent,
		Depth:    h.depth,
		Binding:  cloneBinding(s.binding),
		Goals:    cloneGoals(h.goals),
		Complete: h.complete,
		HasSorry: h.hasSorry,
	}
}

// StartGoal elaborates stmt as a Lean goal in the session's imported modules
// and returns the root saved state.
func (s *Session) StartGoal(ctx context.Context, stmt string) (State, error) {
	return s.StartTheorem(ctx, "", stmt)
}

// StartTheorem executes optional top-level Lean commands in headerSrc (such as
// open declarations, local definitions, or helper lemmas) via processCommands
// and opens a tactic goal for stmt in the resulting context.
func (s *Session) StartTheorem(ctx context.Context, headerSrc, stmt string) (State, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return State{}, ErrSessionClosed
	}
	if err := s.checkFreshnessLocked(ctx); err != nil {
		return State{}, err
	}
	if s.workerDead {
		return State{}, fmt.Errorf("proofstate worker stopped; call Restart: %w", ErrStaleState)
	}
	if len(s.handles) >= s.budget.MaxStates {
		return State{}, fmt.Errorf("live state limit %d reached: %w", s.budget.MaxStates, ErrBudgetExceeded)
	}

	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp struct {
		OK          bool           `json:"ok"`
		Handle      uint64         `json:"handle"`
		Goals       []Goal         `json:"goals"`
		Complete    bool           `json:"complete"`
		HasSorry    bool           `json:"hasSorry"`
		Parameters  int            `json:"parameters"`
		Statement   synthesis.Expr `json:"statement"`
		Diagnostics []Diagnostic   `json:"diagnostics"`
		Error       string         `json:"error"`
	}
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, map[string]any{
		"cmd":    "start_goal",
		"header": headerSrc,
		"stmt":   stmt,
	}, &resp); err != nil {
		return State{}, s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		return State{}, fmt.Errorf("start goal: %s", resp.Error)
	}
	stmtID, err := resp.Statement.ID(resp.Parameters)
	if err != nil {
		// The worker has allocated a checkpoint we cannot identify.
		s.stopWorkerLocked()
		return State{}, fmt.Errorf("identify initial statement: %w", err)
	}
	id := s.newStateIDLocked()
	h := &handleMeta{
		workerID:    resp.Handle,
		depth:       0,
		headerSrc:   headerSrc,
		stmt:        stmt,
		statementID: stmtID,
		goals:       cloneGoals(resp.Goals),
		complete:    resp.Complete,
		hasSorry:    resp.HasSorry,
	}
	s.handles[id] = h
	return s.makeStateLocked(id, h), nil
}

// Goals inspects the goals of saved state id directly from the worker without
// mutating the state.
func (s *Session) Goals(ctx context.Context, id StateID) (State, error) {
	return s.inspectHandle(ctx, id, "goals")
}

// Restore verifies that checkpoint handle id is valid and returns its current
// saved state snapshot. Released or restarted handles return ErrStaleState.
func (s *Session) Restore(ctx context.Context, id StateID) (State, error) {
	return s.inspectHandle(ctx, id, "restore")
}

func (s *Session) inspectHandle(ctx context.Context, id StateID, cmdName string) (State, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return State{}, ErrSessionClosed
	}
	if err := s.checkFreshnessLocked(ctx); err != nil {
		return State{}, err
	}
	h, err := s.lookupHandleLocked(id)
	if err != nil {
		return State{}, err
	}
	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp struct {
		OK       bool   `json:"ok"`
		Goals    []Goal `json:"goals"`
		Complete bool   `json:"complete"`
		HasSorry bool   `json:"hasSorry"`
		Error    string `json:"error"`
	}
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, map[string]any{
		"cmd":    cmdName,
		"handle": h.workerID,
	}, &resp); err != nil {
		return State{}, s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		return State{}, fmt.Errorf("%s %s: %s", cmdName, id, resp.Error)
	}
	h.goals = cloneGoals(resp.Goals)
	h.complete = resp.Complete
	h.hasSorry = resp.HasSorry
	return s.makeStateLocked(id, h), nil
}

// Fork creates an independent checkpoint handle referencing the same saved
// tactic state as id. Releasing either handle does not affect the other.
func (s *Session) Fork(ctx context.Context, id StateID) (StateID, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return "", ErrSessionClosed
	}
	if err := s.checkFreshnessLocked(ctx); err != nil {
		return "", err
	}
	h, err := s.lookupHandleLocked(id)
	if err != nil {
		return "", err
	}
	if len(s.handles) >= s.budget.MaxStates {
		return "", fmt.Errorf("live state limit %d reached: %w", s.budget.MaxStates, ErrBudgetExceeded)
	}
	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp struct {
		OK     bool   `json:"ok"`
		Handle uint64 `json:"handle"`
		Error  string `json:"error"`
	}
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, map[string]any{
		"cmd":    "fork",
		"handle": h.workerID,
	}, &resp); err != nil {
		return "", s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		return "", fmt.Errorf("fork %s: %s", id, resp.Error)
	}
	newID := s.newStateIDLocked()
	s.handles[newID] = &handleMeta{
		workerID:    resp.Handle,
		parent:      id,
		tactic:      "",
		script:      slices.Clone(h.script),
		depth:       h.depth,
		headerSrc:   h.headerSrc,
		stmt:        h.stmt,
		statementID: h.statementID,
		goals:       cloneGoals(h.goals),
		complete:    h.complete,
		hasSorry:    h.hasSorry,
	}
	return newID, nil
}

type workerStepResp struct {
	OK             bool         `json:"ok"`
	Handle         uint64       `json:"handle"`
	Tactic         string       `json:"tactic"`
	Goals          []Goal       `json:"goals"`
	Complete       bool         `json:"complete"`
	HasSorry       bool         `json:"hasSorry"`
	BudgetExceeded bool         `json:"budgetExceeded"`
	Heartbeats     uint64       `json:"heartbeats"`
	ElapsedNS      int64        `json:"elapsedNs"`
	Diagnostics    []Diagnostic `json:"diagnostics"`
	Error          string       `json:"error"`
}

func goalsEqual(a, b []Goal) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].MVarID != b[i].MVarID || a[i].Tag != b[i].Tag || a[i].Target != b[i].Target {
			return false
		}
		if len(a[i].Hyps) != len(b[i].Hyps) {
			return false
		}
		for j := range a[i].Hyps {
			ha, hb := a[i].Hyps[j], b[i].Hyps[j]
			if ha.FVarID != hb.FVarID || ha.UserName != hb.UserName || ha.Type != hb.Type || ha.IsLet != hb.IsLet {
				return false
			}
			if (ha.Value == nil) != (hb.Value == nil) {
				return false
			}
			if ha.Value != nil && *ha.Value != *hb.Value {
				return false
			}
		}
	}
	return true
}

func (s *Session) materializeStepLocked(parentID StateID, parent *handleMeta, raw workerStepResp) StepResult {
	res := StepResult{
		OK:             raw.OK,
		Tactic:         raw.Tactic,
		Diagnostics:    raw.Diagnostics,
		Heartbeats:     raw.Heartbeats,
		Elapsed:        time.Duration(raw.ElapsedNS),
		BudgetExceeded: raw.BudgetExceeded,
		Error:          raw.Error,
	}
	if !raw.OK {
		return res
	}
	newGoals := cloneGoals(raw.Goals)
	progress := (raw.Complete && !parent.complete) || !goalsEqual(parent.goals, newGoals)
	res.Progress = progress

	childScript := make([]string, len(parent.script)+1)
	copy(childScript, parent.script)
	childScript[len(parent.script)] = raw.Tactic

	childID := s.newStateIDLocked()
	child := &handleMeta{
		workerID:    raw.Handle,
		parent:      parentID,
		tactic:      raw.Tactic,
		script:      childScript,
		depth:       parent.depth + 1,
		headerSrc:   parent.headerSrc,
		stmt:        parent.stmt,
		statementID: parent.statementID,
		goals:       newGoals,
		complete:    raw.Complete,
		hasSorry:    raw.HasSorry,
	}
	s.handles[childID] = child
	st := s.makeStateLocked(childID, child)
	res.State = &st
	return res
}

// Try applies tactic to saved state id without modifying id. On tactic failure
// or per-attempt heartbeat/recursion exhaustion, Try returns a StepResult with
// OK == false (and BudgetExceeded == true when a Lean limit tripped) and nil
// error, leaving the worker and parent state intact.
func (s *Session) Try(ctx context.Context, id StateID, tactic string, b Budget) (StepResult, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return StepResult{}, ErrSessionClosed
	}
	if err := s.checkFreshnessLocked(ctx); err != nil {
		return StepResult{}, err
	}
	parent, err := s.lookupHandleLocked(id)
	if err != nil {
		return StepResult{}, err
	}
	eff := mergeBudget(s.budget, b)
	if parent.depth+1 > eff.MaxDepth {
		return StepResult{}, fmt.Errorf("tactic depth %d exceeds limit %d: %w", parent.depth+1, eff.MaxDepth, ErrBudgetExceeded)
	}
	if len(s.handles) >= eff.MaxStates {
		return StepResult{}, fmt.Errorf("live state limit %d reached: %w", eff.MaxStates, ErrBudgetExceeded)
	}

	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, eff.Timeout)
	defer cancel()

	var resp struct {
		OK     bool           `json:"ok"`
		Result workerStepResp `json:"result"`
		Error  string         `json:"error"`
	}
	if err := s.exchangeLocked(reqCtx, eff.MaxOutputBytes, map[string]any{
		"cmd":           "try",
		"handle":        parent.workerID,
		"tactic":        tactic,
		"maxHeartbeats": eff.MaxHeartbeats,
		"maxRecDepth":   eff.MaxRecDepth,
	}, &resp); err != nil {
		return StepResult{}, s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		return StepResult{}, fmt.Errorf("try tactic on %s: %s", id, resp.Error)
	}
	return s.materializeStepLocked(id, parent, resp.Result), nil
}

// TryMany applies every tactic in tactics to the same saved state id in a
// single worker round-trip with strict sibling isolation: every tactic starts
// from the identical saved state id regardless of whether earlier siblings
// succeeded, failed, timed out, or closed the goal.
func (s *Session) TryMany(ctx context.Context, id StateID, tactics []string, b Budget) ([]StepResult, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return nil, ErrSessionClosed
	}
	if err := s.checkFreshnessLocked(ctx); err != nil {
		return nil, err
	}
	parent, err := s.lookupHandleLocked(id)
	if err != nil {
		return nil, err
	}
	if len(tactics) == 0 {
		return []StepResult{}, nil
	}
	eff := mergeBudget(s.budget, b)
	if parent.depth+1 > eff.MaxDepth {
		return nil, fmt.Errorf("tactic depth %d exceeds limit %d: %w", parent.depth+1, eff.MaxDepth, ErrBudgetExceeded)
	}
	if len(s.handles)+len(tactics) > eff.MaxStates {
		return nil, fmt.Errorf("batch of %d tactics would exceed live state limit %d: %w", len(tactics), eff.MaxStates, ErrBudgetExceeded)
	}

	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, eff.Timeout)
	defer cancel()

	var resp struct {
		OK      bool             `json:"ok"`
		Results []workerStepResp `json:"results"`
		Error   string           `json:"error"`
	}
	if err := s.exchangeLocked(reqCtx, eff.MaxOutputBytes, map[string]any{
		"cmd":           "try_many",
		"handle":        parent.workerID,
		"tactics":       tactics,
		"maxHeartbeats": eff.MaxHeartbeats,
		"maxRecDepth":   eff.MaxRecDepth,
	}, &resp); err != nil {
		return nil, s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		return nil, fmt.Errorf("try_many on %s: %s", id, resp.Error)
	}
	if len(resp.Results) != len(tactics) {
		return nil, fmt.Errorf("try_many on %s: expected %d results, got %d", id, len(tactics), len(resp.Results))
	}
	out := make([]StepResult, len(resp.Results))
	for i, raw := range resp.Results {
		out[i] = s.materializeStepLocked(id, parent, raw)
	}
	return out, nil
}

// Script reconstructs the replayable tactic sequence from the root goal to id.
func (s *Session) Script(id StateID) ([]string, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.scriptLocked(id)
}

func (s *Session) scriptLocked(id StateID) ([]string, error) {
	h, err := s.lookupHandleLocked(id)
	if err != nil {
		return nil, err
	}
	return slices.Clone(h.script), nil
}

// Extract extracts the closed statement and proof term from completed state id
// in exp/synthesis.Candidate format. It returns ErrNotComplete if open goals
// remain and ErrHasSorry if the proof contains sorry.
func (s *Session) Extract(ctx context.Context, id StateID) (synthesis.Candidate, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return synthesis.Candidate{}, ErrSessionClosed
	}
	if err := s.checkFreshnessLocked(ctx); err != nil {
		return synthesis.Candidate{}, err
	}
	return s.extractLocked(ctx, id)
}

func (s *Session) extractLocked(ctx context.Context, id StateID) (synthesis.Candidate, error) {
	h, err := s.lookupHandleLocked(id)
	if err != nil {
		return synthesis.Candidate{}, err
	}
	if !h.complete {
		return synthesis.Candidate{}, ErrNotComplete
	}
	if h.hasSorry {
		return synthesis.Candidate{}, ErrHasSorry
	}
	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp struct {
		OK         bool           `json:"ok"`
		Code       string         `json:"code"`
		Parameters int            `json:"parameters"`
		Statement  synthesis.Expr `json:"statement"`
		Proof      synthesis.Expr `json:"proof"`
		Error      string         `json:"error"`
	}
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, map[string]any{
		"cmd":    "extract",
		"handle": h.workerID,
	}, &resp); err != nil {
		return synthesis.Candidate{}, s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		switch resp.Code {
		case "not_complete":
			return synthesis.Candidate{}, ErrNotComplete
		case "has_sorry":
			return synthesis.Candidate{}, ErrHasSorry
		default:
			return synthesis.Candidate{}, fmt.Errorf("extract %s: %s", id, resp.Error)
		}
	}
	cand := synthesis.Candidate{
		Parameters: resp.Parameters,
		Statement:  resp.Statement,
		Proof:      resp.Proof,
	}
	if _, err := cand.Statement.ID(cand.Parameters); err != nil {
		return synthesis.Candidate{}, fmt.Errorf("validate extracted statement: %w", err)
	}
	if _, err := cand.Proof.ID(cand.Parameters); err != nil {
		return synthesis.Candidate{}, fmt.Errorf("validate extracted proof: %w", err)
	}
	return cand, nil
}

// Release frees one or more saved state handles in the worker. Subsequent
// operations using a released StateID return ErrStaleState.
func (s *Session) Release(ctx context.Context, ids ...StateID) error {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return ErrSessionClosed
	}
	if len(ids) == 0 {
		return nil
	}
	workerIDs := make([]uint64, 0, len(ids))
	for _, id := range ids {
		if h, ok := s.handles[id]; ok {
			workerIDs = append(workerIDs, h.workerID)
			delete(s.handles, id)
			s.retired[id] = struct{}{}
		}
	}
	if len(workerIDs) == 0 || s.workerDead || s.invalidated {
		return nil
	}
	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp struct {
		OK    bool   `json:"ok"`
		Error string `json:"error"`
	}
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, map[string]any{
		"cmd":     "release",
		"handles": workerIDs,
	}, &resp); err != nil {
		return s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		return fmt.Errorf("release handles: %s", resp.Error)
	}
	return nil
}

// Restart stops the current worker, invalidates all existing StateIDs (which
// will return ErrStaleState), refreshes the project Binding snapshot, and
// starts a clean worker process.
func (s *Session) Restart(ctx context.Context) error {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return ErrSessionClosed
	}
	s.stopWorkerLocked()
	s.closeCheckerLocked()
	s.clearHandlesLocked()
	s.gen++
	s.nextSeq = 0

	mods, buildSHA, srcSHA, err := batchinspect.Snapshot(ctx, s.root, s.opts.Modules)
	if err != nil {
		return fmt.Errorf("snapshot project inputs on restart: %w", err)
	}
	s.binding.Modules = mods
	s.binding.BuildSHA256 = buildSHA
	s.binding.SourcesSHA256 = srcSHA
	s.invalidated = false

	return s.startWorkerLocked(ctx)
}

// Close stops the worker and any cached independent checker and removes
// temporary files. Close is idempotent.
func (s *Session) Close() error {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return nil
	}
	s.closed = true
	s.clearHandlesLocked()
	s.stopWorkerLocked()
	s.closeCheckerLocked()
	var err error
	if s.dir != "" {
		err = os.RemoveAll(s.dir)
		s.dir = ""
	}
	return err
}
