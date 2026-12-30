package proof

import (
	"context"
	"crypto/rand"
	"errors"
	"fmt"
	"maps"
	"os"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/tmc/golean/expr"
	"github.com/tmc/golean/internal/proofworker"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

type handleMeta struct {
	workerID    uint64
	envWorkerID uint64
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

// Session manages a persistent Lean 4 worker bound to one project snapshot.
// All methods are safe for concurrent use by multiple goroutines. Call Close
// when finished.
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
	nextEnvSeq   uint64
	rootEnv      *Env
	envs         map[uint64]*Env
	retiredEnvs  map[uint64]struct{}
	handles      map[StateID]*handleMeta
	retired      map[StateID]struct{}
	dir          string
	worker       *proofworker.Process
	kernelWorker *proofworker.Process
	closed       bool
	invalidated  bool
	workerDead   bool
}

// Open starts a persistent Lean 4 elaboration and proof worker for the project
// containing dir. The context bounds toolchain checks and worker startup/ping
// only; canceling ctx after Open returns does not close the session.
//
// Only open trusted local workspaces.
func Open(ctx context.Context, dir string, opts OpenOptions) (*Session, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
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
	mods, buildSHA, srcSHA, err := proofworker.Snapshot(ctx, root, opts.Modules)
	if err != nil {
		if errors.Is(err, proofworker.ErrStaleBuild) {
			return nil, fmt.Errorf("%w: %v", ErrStaleBuild, err)
		}
		return nil, fmt.Errorf("snapshot project inputs: %w", err)
	}
	tmp, err := os.MkdirTemp("", "golean-proof-")
	if err != nil {
		return nil, fmt.Errorf("create proof temp dir: %w", err)
	}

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
			Options:       cloneMap(opts.Options),
			SourceVersion: opts.SourceVersion,
		},
		sessionTag:  shortTag(),
		gen:         1,
		envs:        make(map[uint64]*Env),
		retiredEnvs: make(map[uint64]struct{}),
		handles:     make(map[StateID]*handleMeta),
		retired:     make(map[StateID]struct{}),
		dir:         tmp,
	}
	s.rootEnv = &Env{session: s, id: 0, workerID: 0, gen: 1, isRoot: true}
	if err := s.startWorkerLocked(ctx); err != nil {
		_ = s.Close()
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

// Root returns the base imported environment branch for this session.
// The root branch cannot be released independently.
func (s *Session) Root() *Env {
	s.mu.Lock()
	defer s.mu.Unlock()
	return s.rootEnv
}

// Binding returns a copy of the project binding for this session.
func (s *Session) Binding() Binding {
	s.mu.Lock()
	defer s.mu.Unlock()
	return cloneBinding(s.binding)
}

func (s *Session) provenanceLocked() Provenance {
	wh := proofworker.WorkerHash()
	mod := ""
	if len(s.binding.Modules) == 1 {
		mod = s.binding.Modules[0]
	}
	return Provenance{
		Toolchain:     s.binding.Toolchain,
		BuildSHA256:   s.binding.BuildSHA256,
		SourcesSHA256: s.binding.SourcesSHA256,
		InputsDigest:  s.binding.BuildSHA256,
		Module:        mod,
		Modules:       slices.Clone(s.binding.Modules),
		WorkerSHA256:  fmt.Sprintf("%x", wh),
	}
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
	_, b, src, err := proofworker.Snapshot(ctx, s.root, s.binding.Modules)
	if err != nil {
		if ctx.Err() != nil {
			return ctx.Err()
		}
		if errors.Is(err, proofworker.ErrStaleBuild) {
			s.invalidateInputsLocked()
			return fmt.Errorf("%w: %v", ErrStaleBuild, err)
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
	s.stopWorkersLocked()
}

func (s *Session) clearHandlesLocked() {
	clear(s.handles)
	clear(s.retired)
	for id := range s.envs {
		s.retiredEnvs[id] = struct{}{}
	}
	clear(s.envs)
}

func (s *Session) stopWorkersLocked() {
	s.workerDead = true
	if s.worker != nil {
		s.worker.Stop()
		s.worker = nil
	}
	if s.kernelWorker != nil {
		s.kernelWorker.Stop()
		s.kernelWorker = nil
	}
}

func (s *Session) startWorkerLocked(ctx context.Context) error {
	w, err := proofworker.Start(ctx, proofworker.StartConfig{
		Root:       s.root,
		Toolchain:  s.tc,
		TmpDir:     s.dir,
		Modules:    s.binding.Modules,
		Options:    s.binding.Options,
		UseCache:   s.opts.UseCache,
		KernelOnly: false,
		MaxBytes:   s.budget.MaxOutputBytes,
	})
	if err != nil {
		return err
	}
	s.worker = w
	s.workerDead = false
	return s.checkFreshnessLocked(ctx)
}

func (s *Session) ensureKernelWorkerLocked(ctx context.Context) (*proofworker.Process, error) {
	if s.kernelWorker != nil && !s.kernelWorker.Dead() {
		return s.kernelWorker, nil
	}
	kw, err := proofworker.Start(ctx, proofworker.StartConfig{
		Root:       s.root,
		Toolchain:  s.tc,
		TmpDir:     s.dir,
		Modules:    s.binding.Modules,
		Options:    s.binding.Options,
		UseCache:   s.opts.UseCache,
		KernelOnly: true,
		MaxBytes:   s.budget.MaxOutputBytes,
	})
	if err != nil {
		return nil, err
	}
	s.kernelWorker = kw
	return kw, nil
}

func (s *Session) exchangeLocked(ctx context.Context, maxBytes int, payload map[string]any, dst any) error {
	if s.workerDead || s.worker == nil {
		return ErrStaleHandle
	}
	err := s.worker.Exchange(ctx, maxBytes, payload, dst)
	if err != nil {
		s.clearHandlesLocked()
		s.stopWorkersLocked()
		if errors.Is(err, proofworker.ErrBudgetExceeded) {
			return fmt.Errorf("%w: %v", ErrBudgetExceeded, err)
		}
		return err
	}
	return nil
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

func (s *Session) newStateIDLocked() StateID {
	s.nextSeq++
	return StateID(fmt.Sprintf("pr-%s-g%d-h%d", s.sessionTag, s.gen, s.nextSeq))
}

func (s *Session) lookupHandleLocked(id StateID) (*handleMeta, error) {
	if s.closed {
		return nil, ErrSessionClosed
	}
	if s.invalidated {
		return nil, ErrInputsChanged
	}
	if id == "" || !strings.HasPrefix(string(id), "pr-") {
		return nil, ErrStaleHandle
	}
	if h, ok := s.handles[id]; ok {
		if s.workerDead {
			return nil, ErrStaleHandle
		}
		return h, nil
	}
	return nil, ErrStaleHandle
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

// Goals inspects the goals of saved state id directly from the worker.
func (s *Session) Goals(ctx context.Context, id StateID) (State, error) {
	return s.inspectHandle(ctx, id, "goals")
}

// Restore verifies that checkpoint handle id is valid and returns its saved
// state snapshot.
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
		return State{}, fmt.Errorf("%s %s: %s: %w", cmdName, id, resp.Error, ErrStaleHandle)
	}
	h.goals = cloneGoals(resp.Goals)
	h.complete = resp.Complete
	h.hasSorry = resp.HasSorry
	return s.makeStateLocked(id, h), nil
}

// ForkState creates an independent checkpoint handle referencing the same saved
// tactic state as id. Releasing either handle does not affect the other.
func (s *Session) ForkState(ctx context.Context, id StateID) (StateID, error) {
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
		envWorkerID: h.envWorkerID,
		parent:      id,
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
		envWorkerID: parent.envWorkerID,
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

// Try applies tactic to saved state id without modifying id.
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
// single worker round-trip with strict sibling isolation.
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

// Extract extracts the closed theorem declaration and tactic script from
// completed state id. Returns ErrNotComplete if open goals remain and
// ErrHasSorry if the proof contains or depends on sorryAx.
func (s *Session) Extract(ctx context.Context, id StateID) (*expr.TheoremDecl, []string, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return nil, nil, ErrSessionClosed
	}
	if err := s.checkFreshnessLocked(ctx); err != nil {
		return nil, nil, err
	}
	decl, _, _, err := s.extractLocked(ctx, id)
	if err != nil {
		return nil, nil, err
	}
	script, err := s.scriptLocked(id)
	if err != nil {
		return nil, nil, err
	}
	return decl, script, nil
}

func (s *Session) extractLocked(ctx context.Context, id StateID) (*expr.TheoremDecl, string, string, error) {
	h, err := s.lookupHandleLocked(id)
	if err != nil {
		return nil, "", "", err
	}
	if !h.complete {
		return nil, "", "", ErrNotComplete
	}
	if h.hasSorry {
		return nil, "", "", ErrHasSorry
	}
	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp struct {
		OK          bool                    `json:"ok"`
		Code        string                  `json:"code"`
		LevelParams [][]proofworker.Component `json:"levelParams"`
		Statement   proofworker.Expr        `json:"statement"`
		Proof       proofworker.Expr        `json:"proof"`
		Error       string                  `json:"error"`
	}
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, map[string]any{
		"cmd":    "extract",
		"handle": h.workerID,
	}, &resp); err != nil {
		return nil, "", "", s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		switch resp.Code {
		case "not_complete":
			return nil, "", "", ErrNotComplete
		case "has_sorry":
			return nil, "", "", ErrHasSorry
		default:
			return nil, "", "", fmt.Errorf("extract %s: %s: %w", id, resp.Error, ErrRejected)
		}
	}
	params, err := proofworker.NamesFromComponents(resp.LevelParams)
	if err != nil {
		return nil, "", "", fmt.Errorf("extract %s level params: %w", id, err)
	}
	stmtExpr, err := resp.Statement.ToAST(params)
	if err != nil {
		return nil, "", "", fmt.Errorf("extract %s statement: %w", id, err)
	}
	proofExpr, err := resp.Proof.ToAST(params)
	if err != nil {
		return nil, "", "", fmt.Errorf("extract %s proof: %w", id, err)
	}
	decl := &expr.TheoremDecl{
		Name:   expr.StrName("_golean_extracted"),
		Params: params,
		Type:   stmtExpr,
		Value:  proofExpr,
	}
	if err := decl.Validate(); err != nil {
		return nil, "", "", fmt.Errorf("validate extracted theorem: %w", err)
	}
	stmtID, err := expr.CanonicalHash(stmtExpr, params)
	if err != nil {
		return nil, "", "", fmt.Errorf("hash extracted statement: %w", err)
	}
	bodyID, err := expr.CanonicalHash(proofExpr, params)
	if err != nil {
		return nil, "", "", fmt.Errorf("hash extracted proof: %w", err)
	}
	return decl, stmtID, bodyID, nil
}

// ReleaseState frees one or more saved state handles in the worker.
// Subsequent operations using a released StateID return ErrStaleHandle.
func (s *Session) ReleaseState(ctx context.Context, ids ...StateID) error {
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

// Restart stops the current workers, invalidates all existing *Env,
// *ElaboratedProp, and StateID handles (which will return ErrStaleHandle),
// refreshes the project Binding snapshot, and starts a clean worker process.
func (s *Session) Restart(ctx context.Context) error {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return ErrSessionClosed
	}
	s.clearHandlesLocked()
	s.stopWorkersLocked()
	s.gen++
	s.nextSeq = 0
	s.nextEnvSeq = 0
	s.rootEnv = &Env{session: s, id: 0, workerID: 0, gen: s.gen, isRoot: true}

	mods, buildSHA, srcSHA, err := proofworker.Snapshot(ctx, s.root, s.opts.Modules)
	if err != nil {
		if errors.Is(err, proofworker.ErrStaleBuild) {
			return fmt.Errorf("%w: %v", ErrStaleBuild, err)
		}
		return fmt.Errorf("snapshot project inputs on restart: %w", err)
	}
	s.binding.Modules = mods
	s.binding.BuildSHA256 = buildSHA
	s.binding.SourcesSHA256 = srcSHA
	s.invalidated = false

	return s.startWorkerLocked(ctx)
}

// Close stops all worker processes and removes temporary files. Close is
// idempotent and safe to call concurrently.
func (s *Session) Close() error {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return nil
	}
	s.closed = true
	s.clearHandlesLocked()
	s.stopWorkersLocked()
	var err error
	if s.dir != "" {
		err = os.RemoveAll(s.dir)
		s.dir = ""
	}
	return err
}
