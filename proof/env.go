package proof

import (
	"context"
	"errors"
	"fmt"
	"slices"
	"strings"

	"github.com/tmc/golean/expr"
	"github.com/tmc/golean/internal/proofworker"
)

// Env is a handle to an isolated, immutable-branch Lean environment inside a
// [Session]. Operations that extend the environment ([Env.AddDecl],
// [Env.DefineTheorem]) return a new child *Env without modifying the receiver
// or any sibling *Env branch.
type Env struct {
	session  *Session
	id       uint64
	workerID uint64
	gen      uint64
	isRoot   bool
}

func (e *Env) lockAndCheck(ctx context.Context) (*Session, uint64, error) {
	if e == nil || e.session == nil {
		return nil, 0, ErrStaleHandle
	}
	s := e.session
	s.mu.Lock()
	if s.closed {
		s.mu.Unlock()
		return nil, 0, ErrSessionClosed
	}
	if err := s.checkFreshnessLocked(ctx); err != nil {
		s.mu.Unlock()
		return nil, 0, err
	}
	wid, err := s.lookupEnvLocked(e)
	if err != nil {
		s.mu.Unlock()
		return nil, 0, err
	}
	return s, wid, nil
}

func (s *Session) lookupEnvLocked(e *Env) (uint64, error) {
	if s.closed {
		return 0, ErrSessionClosed
	}
	if e == nil || e.session != s || e.gen != s.gen {
		return 0, ErrStaleHandle
	}
	if s.invalidated {
		return 0, ErrInputsChanged
	}
	if s.workerDead {
		return 0, ErrStaleHandle
	}
	if e.isRoot {
		return 0, nil
	}
	live, ok := s.envs[e.id]
	if !ok || live != e {
		return 0, ErrStaleHandle
	}
	return e.workerID, nil
}

// Fork creates an independent environment branch starting from e's current
// declarations. Releasing or extending the child branch never affects e.
func (e *Env) Fork(ctx context.Context) (*Env, error) {
	s, wid, err := e.lockAndCheck(ctx)
	if err != nil {
		return nil, err
	}
	defer s.mu.Unlock()

	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp struct {
		OK        bool   `json:"ok"`
		Stale     bool   `json:"stale"`
		EnvHandle uint64 `json:"envHandle"`
		Error     string `json:"error"`
	}
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, map[string]any{
		"cmd":       "env_fork",
		"envHandle": wid,
	}, &resp); err != nil {
		return nil, s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		if resp.Stale {
			return nil, fmt.Errorf("fork env: %s: %w", resp.Error, ErrStaleHandle)
		}
		return nil, fmt.Errorf("fork env: %s: %w", resp.Error, ErrRejected)
	}
	s.nextEnvSeq++
	child := &Env{
		session:  s,
		id:       s.nextEnvSeq,
		workerID: resp.EnvHandle,
		gen:      s.gen,
	}
	s.envs[child.id] = child
	return child, nil
}

// Release retires a forked environment branch so future operations on it (and
// any *ElaboratedProp elaborated against it) return ErrStaleHandle.
// The root environment cannot be released independently.
func (e *Env) Release(ctx context.Context) error {
	if e == nil || e.session == nil {
		return ErrStaleHandle
	}
	s := e.session
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return ErrSessionClosed
	}
	if e.isRoot {
		return fmt.Errorf("cannot release root environment: %w", ErrRejected)
	}
	if e.gen != s.gen {
		return ErrStaleHandle
	}
	live, ok := s.envs[e.id]
	if !ok || live != e {
		return ErrStaleHandle
	}
	delete(s.envs, e.id)
	s.retiredEnvs[e.id] = struct{}{}

	if s.workerDead || s.invalidated {
		return nil
	}
	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp struct {
		OK    bool   `json:"ok"`
		Error string `json:"error"`
	}
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, map[string]any{
		"cmd":        "env_release",
		"envHandles": []uint64{e.workerID},
	}, &resp); err != nil {
		return s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		return fmt.Errorf("release env: %s", resp.Error)
	}
	return nil
}

type wireDeclResp struct {
	OK               bool                      `json:"ok"`
	Stale            bool                      `json:"stale"`
	Code             string                    `json:"code"`
	Error            string                    `json:"error"`
	EnvHandle        uint64                    `json:"envHandle"`
	Name             []proofworker.Component   `json:"name"`
	Kind             string                    `json:"kind"`
	Module           string                    `json:"module"`
	Universes        [][]proofworker.Component `json:"universes"`
	Type             proofworker.Expr          `json:"type"`
	PrettyType       string                    `json:"prettyType"`
	HasValue         bool                      `json:"hasValue"`
	Value            proofworker.Expr          `json:"value"`
	Axioms           []string                  `json:"axioms"`
	Dependencies     []string                  `json:"dependencies"`
	Unsafe           bool                      `json:"unsafe"`
	PolicyViolations []string                  `json:"policyViolations"`
	Diagnostics      []Diagnostic              `json:"diagnostics"`
	Info             *wireDeclResp             `json:"info,omitempty"`
}

func (s *Session) decodeDeclInfo(resp *wireDeclResp) (*DeclInfo, error) {
	name, err := proofworker.NameFromComponents(resp.Name)
	if err != nil {
		return nil, fmt.Errorf("decode declaration name: %w", err)
	}
	univs, err := proofworker.NamesFromComponents(resp.Universes)
	if err != nil {
		return nil, fmt.Errorf("decode declaration universes: %w", err)
	}
	var tyAST expr.Expr
	var stmtID string
	if len(resp.Type) > 0 {
		tyAST, err = resp.Type.ToAST(univs)
		if err != nil {
			return nil, fmt.Errorf("decode declaration type: %w", err)
		}
		stmtID, err = expr.CanonicalHash(tyAST, univs)
		if err != nil {
			return nil, fmt.Errorf("hash declaration type: %w", err)
		}
	}
	var valAST expr.Expr
	var bodyID string
	if resp.HasValue && len(resp.Value) > 0 {
		valAST, err = resp.Value.ToAST(univs)
		if err != nil {
			return nil, fmt.Errorf("decode declaration value: %w", err)
		}
		bodyID, err = expr.CanonicalHash(valAST, univs)
		if err != nil {
			return nil, fmt.Errorf("hash declaration value: %w", err)
		}
	}
	axs := slices.Clone(resp.Axioms)
	if axs == nil {
		axs = []string{}
	}
	return &DeclInfo{
		Name:         name,
		Kind:         resp.Kind,
		Module:       resp.Module,
		Universes:    univs,
		Type:         tyAST,
		PrettyType:   resp.PrettyType,
		HasValue:     resp.HasValue,
		Value:        valAST,
		StatementID:  stmtID,
		BodyID:       bodyID,
		Axioms:       axs,
		Dependencies: slices.Clone(resp.Dependencies),
		Unsafe:       resp.Unsafe,
		Diagnostics:  slices.Clone(resp.Diagnostics),
		Provenance:   s.provenanceLocked(),
	}, nil
}

// Lookup inspects declaration name in e's environment branch.
func (e *Env) Lookup(ctx context.Context, name expr.Name) (*DeclInfo, error) {
	if name.IsAnonymous() {
		return nil, fmt.Errorf("lookup anonymous name: %w", ErrRejected)
	}
	nameCS, err := proofworker.NameToComponents(name)
	if err != nil {
		return nil, fmt.Errorf("lookup %s: %w: %v", name, ErrRejected, err)
	}
	s, wid, err := e.lockAndCheck(ctx)
	if err != nil {
		return nil, err
	}
	defer s.mu.Unlock()

	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp wireDeclResp
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, map[string]any{
		"cmd":       "env_lookup",
		"envHandle": wid,
		"name":      nameCS,
	}, &resp); err != nil {
		return nil, s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		if resp.Stale {
			return nil, fmt.Errorf("lookup %s: %s: %w", name, resp.Error, ErrStaleHandle)
		}
		return nil, fmt.Errorf("lookup %s: %s: %w", name, resp.Error, ErrRejected)
	}
	return s.decodeDeclInfo(&resp)
}

// ParseExpr parses and elaborates src as a closed Lean term expression in e.
func (e *Env) ParseExpr(ctx context.Context, src string) (expr.Expr, []Diagnostic, error) {
	if strings.TrimSpace(src) == "" {
		return nil, nil, fmt.Errorf("parse empty expression: %w", ErrRejected)
	}
	s, wid, err := e.lockAndCheck(ctx)
	if err != nil {
		return nil, nil, err
	}
	defer s.mu.Unlock()

	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp struct {
		OK          bool                      `json:"ok"`
		Stale       bool                      `json:"stale"`
		LevelParams [][]proofworker.Component `json:"levelParams"`
		Expr        proofworker.Expr          `json:"expr"`
		Diagnostics []Diagnostic              `json:"diagnostics"`
		Error       string                    `json:"error"`
	}
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, map[string]any{
		"cmd":       "parse_expr",
		"envHandle": wid,
		"src":       src,
	}, &resp); err != nil {
		return nil, nil, s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		if resp.Stale {
			return nil, resp.Diagnostics, fmt.Errorf("parse expression: %s: %w", resp.Error, ErrStaleHandle)
		}
		return nil, resp.Diagnostics, fmt.Errorf("parse expression: %s: %w", resp.Error, ErrRejected)
	}
	lps, err := proofworker.NamesFromComponents(resp.LevelParams)
	if err != nil {
		return nil, resp.Diagnostics, fmt.Errorf("parse expression level params: %w", err)
	}
	out, err := resp.Expr.ToAST(lps)
	if err != nil {
		return nil, resp.Diagnostics, fmt.Errorf("decode parsed expression: %w", err)
	}
	if err := proofworker.ValidateClosedExpr(out, lps); err != nil {
		return nil, resp.Diagnostics, fmt.Errorf("parsed expression is open: %v: %w", err, ErrRejected)
	}
	return out, resp.Diagnostics, nil
}

// PrettyPrint formats closed expression x using Lean's pretty-printer in e.
// Open or invalid expressions are rejected with ErrRejected.
func (e *Env) PrettyPrint(ctx context.Context, levelParams []expr.Name, x expr.Expr) (string, error) {
	wireExpr, lpCS, err := encodeClosedArg(x, levelParams)
	if err != nil {
		return "", fmt.Errorf("pretty print: %v: %w", err, ErrRejected)
	}
	s, wid, err := e.lockAndCheck(ctx)
	if err != nil {
		return "", err
	}
	defer s.mu.Unlock()

	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp struct {
		OK    bool   `json:"ok"`
		Stale bool   `json:"stale"`
		Text  string `json:"text"`
		Error string `json:"error"`
	}
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, map[string]any{
		"cmd":         "pretty_print",
		"envHandle":   wid,
		"levelParams": lpCS,
		"expr":        wireExpr,
	}, &resp); err != nil {
		return "", s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		if resp.Stale {
			return "", fmt.Errorf("pretty print: %s: %w", resp.Error, ErrStaleHandle)
		}
		return "", fmt.Errorf("pretty print: %s: %w", resp.Error, ErrRejected)
	}
	return resp.Text, nil
}

// InferType infers the type of closed expression x under opts (ModeKernel or
// ModeMeta with Reducibility). Open or ill-typed expressions return ErrRejected.
func (e *Env) InferType(ctx context.Context, levelParams []expr.Name, x expr.Expr, opts EvalOptions) (expr.Expr, error) {
	wireExpr, lpCS, err := encodeClosedArg(x, levelParams)
	if err != nil {
		return nil, fmt.Errorf("infer type: %v: %w", err, ErrRejected)
	}
	modeStr, redStr, err := evalModeStrings(opts)
	if err != nil {
		return nil, err
	}
	s, wid, err := e.lockAndCheck(ctx)
	if err != nil {
		return nil, err
	}
	defer s.mu.Unlock()

	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp struct {
		OK          bool                      `json:"ok"`
		Stale       bool                      `json:"stale"`
		LevelParams [][]proofworker.Component `json:"levelParams"`
		Expr        proofworker.Expr          `json:"expr"`
		Error       string                    `json:"error"`
	}
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, map[string]any{
		"cmd":          "infer_type",
		"envHandle":    wid,
		"levelParams":  lpCS,
		"expr":         wireExpr,
		"mode":         modeStr,
		"reducibility": redStr,
	}, &resp); err != nil {
		return nil, s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		if resp.Stale {
			return nil, fmt.Errorf("infer type: %s: %w", resp.Error, ErrStaleHandle)
		}
		return nil, fmt.Errorf("infer type: %s: %w", resp.Error, ErrRejected)
	}
	outLPs, err := proofworker.NamesFromComponents(resp.LevelParams)
	if err != nil {
		return nil, fmt.Errorf("infer type level params: %w", err)
	}
	return resp.Expr.ToAST(outLPs)
}

// WHNF reduces closed expression x to weak head normal form under opts
// (ModeKernel or ModeMeta with Reducibility).
func (e *Env) WHNF(ctx context.Context, levelParams []expr.Name, x expr.Expr, opts EvalOptions) (expr.Expr, error) {
	wireExpr, lpCS, err := encodeClosedArg(x, levelParams)
	if err != nil {
		return nil, fmt.Errorf("whnf: %v: %w", err, ErrRejected)
	}
	modeStr, redStr, err := evalModeStrings(opts)
	if err != nil {
		return nil, err
	}
	s, wid, err := e.lockAndCheck(ctx)
	if err != nil {
		return nil, err
	}
	defer s.mu.Unlock()

	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp struct {
		OK          bool                      `json:"ok"`
		Stale       bool                      `json:"stale"`
		LevelParams [][]proofworker.Component `json:"levelParams"`
		Expr        proofworker.Expr          `json:"expr"`
		Error       string                    `json:"error"`
	}
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, map[string]any{
		"cmd":          "whnf",
		"envHandle":    wid,
		"levelParams":  lpCS,
		"expr":         wireExpr,
		"mode":         modeStr,
		"reducibility": redStr,
	}, &resp); err != nil {
		return nil, s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		if resp.Stale {
			return nil, fmt.Errorf("whnf: %s: %w", resp.Error, ErrStaleHandle)
		}
		return nil, fmt.Errorf("whnf: %s: %w", resp.Error, ErrRejected)
	}
	outLPs, err := proofworker.NamesFromComponents(resp.LevelParams)
	if err != nil {
		return nil, fmt.Errorf("whnf level params: %w", err)
	}
	return resp.Expr.ToAST(outLPs)
}

// IsDefEq tests whether closed expressions a and b are definitionally equal
// under opts (ModeKernel or ModeMeta with Reducibility).
func (e *Env) IsDefEq(ctx context.Context, levelParams []expr.Name, a, b expr.Expr, opts EvalOptions) (bool, error) {
	wireA, lpCS, err := encodeClosedArg(a, levelParams)
	if err != nil {
		return false, fmt.Errorf("is_def_eq a: %v: %w", err, ErrRejected)
	}
	wireB, _, err := encodeClosedArg(b, levelParams)
	if err != nil {
		return false, fmt.Errorf("is_def_eq b: %v: %w", err, ErrRejected)
	}
	modeStr, redStr, err := evalModeStrings(opts)
	if err != nil {
		return false, err
	}
	s, wid, err := e.lockAndCheck(ctx)
	if err != nil {
		return false, err
	}
	defer s.mu.Unlock()

	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp struct {
		OK    bool   `json:"ok"`
		Stale bool   `json:"stale"`
		Equal bool   `json:"equal"`
		Error string `json:"error"`
	}
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, map[string]any{
		"cmd":          "is_def_eq",
		"envHandle":    wid,
		"levelParams":  lpCS,
		"a":            wireA,
		"b":            wireB,
		"mode":         modeStr,
		"reducibility": redStr,
	}, &resp); err != nil {
		return false, s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		if resp.Stale {
			return false, fmt.Errorf("is_def_eq: %s: %w", resp.Error, ErrStaleHandle)
		}
		return false, fmt.Errorf("is_def_eq: %s: %w", resp.Error, ErrRejected)
	}
	return resp.Equal, nil
}

// Elaborate elaborates propSrc as a closed Lean proposition in e and binds
// the resulting [*ElaboratedProp] to e and its originating [*Session].
func (e *Env) Elaborate(ctx context.Context, propSrc string) (*ElaboratedProp, error) {
	if strings.TrimSpace(propSrc) == "" {
		return nil, fmt.Errorf("elaborate empty proposition: %w", ErrRejected)
	}
	s, wid, err := e.lockAndCheck(ctx)
	if err != nil {
		return nil, err
	}
	defer s.mu.Unlock()

	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp struct {
		OK          bool                      `json:"ok"`
		Stale       bool                      `json:"stale"`
		LevelParams [][]proofworker.Component `json:"levelParams"`
		Expr        proofworker.Expr          `json:"expr"`
		PrettyType  string                    `json:"prettyType"`
		Diagnostics []Diagnostic              `json:"diagnostics"`
		Error       string                    `json:"error"`
	}
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, map[string]any{
		"cmd":       "elaborate",
		"envHandle": wid,
		"src":       propSrc,
	}, &resp); err != nil {
		return nil, s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		if resp.Stale {
			return nil, fmt.Errorf("elaborate proposition: %s: %w", resp.Error, ErrStaleHandle)
		}
		return nil, fmt.Errorf("elaborate proposition: %s: %w", resp.Error, ErrRejected)
	}
	lps, err := proofworker.NamesFromComponents(resp.LevelParams)
	if err != nil {
		return nil, fmt.Errorf("elaborate level params: %w", err)
	}
	ty, err := resp.Expr.ToAST(lps)
	if err != nil {
		return nil, fmt.Errorf("decode elaborated proposition: %w", err)
	}
	stmtID, err := expr.CanonicalHash(ty, lps)
	if err != nil {
		return nil, fmt.Errorf("hash proposition: %w", err)
	}
	exactID, err := expr.ExactHash(ty, lps)
	if err != nil {
		return nil, fmt.Errorf("exact hash proposition: %w", err)
	}
	return &ElaboratedProp{
		StatementID: stmtID,
		ExactID:     exactID,
		Type:        ty,
		LevelParams: lps,
		PrettyType:  resp.PrettyType,
		Diagnostics: resp.Diagnostics,
		session:     s,
		env:         e,
		gen:         s.gen,
	}, nil
}

// ProofRequest pairs a proposition elaborated in the receiving environment
// with a tactic script (without the leading by).
type ProofRequest struct {
	Prop  *ElaboratedProp
	Proof string
}

// ProofCheck contains the result and error that CheckProof would return for
// one request. A rejected proof may still have diagnostics in Result.
type ProofCheck struct {
	Result *ProofResult
	Err    error
}

// CheckProofs checks requests in order against the same environment. It
// checks project inputs before and after the batch. No results are returned
// on input changes, invalid handles, cancellation or worker failure.
// Proof rejections are reported individually. Each request has the session's
// normal budget. Use a context deadline to bound the whole batch.
//
// Like CheckProof, this does not run a fresh replay. Use [Session.VerifyReplay]
// for a completed tactic state that needs independent replay.
func (e *Env) CheckProofs(ctx context.Context, requests []ProofRequest, policy AxiomPolicy) ([]ProofCheck, error) {
	s, wid, err := e.lockAndCheck(ctx)
	if err != nil {
		return nil, err
	}
	defer s.mu.Unlock()
	return s.checkBatchLocked(ctx, requests, func(req ProofRequest) (*ProofResult, error) {
		return e.checkProofLocked(ctx, wid, req.Prop, req.Proof, policy)
	})
}

func (s *Session) checkBatchLocked(ctx context.Context, requests []ProofRequest, check func(ProofRequest) (*ProofResult, error)) ([]ProofCheck, error) {
	results := make([]ProofCheck, len(requests))
	for i, req := range requests {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		result, err := check(req)
		if err != nil && !errors.Is(err, ErrRejected) && !errors.Is(err, ErrNotComplete) && !errors.Is(err, ErrHasSorry) && !errors.Is(err, ErrPolicyViolation) {
			return nil, fmt.Errorf("proof %d: %w", i, err)
		}
		results[i] = ProofCheck{Result: result, Err: err}
	}
	if err := s.checkFreshnessLocked(ctx); err != nil {
		return nil, err
	}
	return results, nil
}

// CheckProof elaborates `by <proofSrc>` against prop in e without mutating e,
// kernel-checks the proof term, and enforces policy (unconditionally rejecting
// sorryAx).
func (e *Env) CheckProof(ctx context.Context, prop *ElaboratedProp, proofSrc string, policy AxiomPolicy) (*ProofResult, error) {
	s, wid, err := e.lockAndCheck(ctx)
	if err != nil {
		return nil, err
	}
	defer s.mu.Unlock()
	return e.checkProofLocked(ctx, wid, prop, proofSrc, policy)
}

func (e *Env) checkProofLocked(ctx context.Context, wid uint64, prop *ElaboratedProp, proofSrc string, policy AxiomPolicy) (*ProofResult, error) {
	s := e.session
	if prop == nil {
		return nil, fmt.Errorf("nil elaborated proposition: %w", ErrRejected)
	}
	if strings.TrimSpace(proofSrc) == "" {
		return &ProofResult{StatementID: prop.StatementID}, fmt.Errorf("empty proof script: %w", ErrRejected)
	}
	if prop.session == nil || prop.session != s || prop.gen != s.gen || prop.env != e {
		return nil, ErrStaleHandle
	}

	id, err := expr.CanonicalHash(prop.Type, prop.LevelParams)
	if err != nil || id != prop.StatementID {
		return nil, fmt.Errorf("proposition identity changed: %w", ErrStaleHandle)
	}

	wireProp, lpCS, err := encodeClosedArg(prop.Type, prop.LevelParams)
	if err != nil {
		return nil, fmt.Errorf("encode proposition: %v: %w", err, ErrRejected)
	}

	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp struct {
		OK               bool                      `json:"ok"`
		Stale            bool                      `json:"stale"`
		Code             string                    `json:"code"`
		Error            string                    `json:"error"`
		LevelParams      [][]proofworker.Component `json:"levelParams"`
		Proof            proofworker.Expr          `json:"proof"`
		Dependencies     []string                  `json:"dependencies"`
		Axioms           []string                  `json:"axioms"`
		PolicyViolations []string                  `json:"policyViolations"`
		Diagnostics      []Diagnostic              `json:"diagnostics"`
	}
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, map[string]any{
		"cmd":         "check_proof",
		"envHandle":   wid,
		"levelParams": lpCS,
		"prop":        wireProp,
		"proof":       proofSrc,
		"policy":      policyWire(policy),
	}, &resp); err != nil {
		return nil, s.mapRPCError(ctx, budgetTimeout, err)
	}
	if resp.Stale {
		return nil, fmt.Errorf("check proof: %s: %w", resp.Error, ErrStaleHandle)
	}

	prov := s.provenanceLocked()
	var bodyID string
	if len(resp.Proof) > 0 {
		outLPs, lerr := proofworker.NamesFromComponents(resp.LevelParams)
		if lerr == nil {
			if pAST, perr := resp.Proof.ToAST(outLPs); perr == nil {
				bodyID, _ = expr.CanonicalHash(pAST, outLPs)
			}
		}
	}
	axs := slices.Clone(resp.Axioms)
	if axs == nil {
		axs = []string{}
	}
	violations := policy.Disallowed(axs)
	res := &ProofResult{
		Proved:           resp.OK && len(violations) == 0 && !slices.Contains(axs, "sorryAx"),
		StatementID:      prop.StatementID,
		BodyID:           bodyID,
		Diagnostics:      slices.Clone(resp.Diagnostics),
		Dependencies:     slices.Clone(resp.Dependencies),
		Axioms:           axs,
		PolicyViolations: violations,
		Provenance:       prov,
	}

	if resp.Code == "has_sorry" || slices.Contains(axs, "sorryAx") {
		res.Proved = false
		return res, fmt.Errorf("check proof: %w", ErrHasSorry)
	}
	if resp.Code == "not_complete" {
		res.Proved = false
		return res, fmt.Errorf("check proof: %s: %w", resp.Error, ErrNotComplete)
	}
	if resp.Code == "policy_violation" || len(violations) > 0 {
		res.Proved = false
		return res, fmt.Errorf("check proof: %s: %w", strings.Join(violations, ", "), ErrPolicyViolation)
	}
	if !resp.OK {
		res.Proved = false
		return res, fmt.Errorf("check proof: %s: %w", resp.Error, ErrRejected)
	}
	return res, nil
}

// CheckDecl kernel-checks decl against e without modifying e, and enforces policy.
func (e *Env) CheckDecl(ctx context.Context, decl expr.Decl, policy AxiomPolicy) (*DeclInfo, error) {
	wireDecl, err := proofworker.DeclToWire(decl)
	if err != nil {
		return nil, fmt.Errorf("validate declaration: %v: %w", err, ErrRejected)
	}
	s, wid, err := e.lockAndCheck(ctx)
	if err != nil {
		return nil, err
	}
	defer s.mu.Unlock()

	wireDecl["cmd"] = "check_decl"
	wireDecl["envHandle"] = wid
	wireDecl["policy"] = policyWire(policy)

	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp wireDeclResp
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, wireDecl, &resp); err != nil {
		return nil, s.mapRPCError(ctx, budgetTimeout, err)
	}
	return s.handleDeclResponse(&resp, policy)
}

// AddDecl kernel-checks decl against e, enforces policy, and returns a new
// isolated child *Env containing decl. On any error, no child *Env is returned
// and neither e nor any sibling branch is modified.
func (e *Env) AddDecl(ctx context.Context, decl expr.Decl, policy AxiomPolicy) (*Env, *DeclInfo, error) {
	wireDecl, err := proofworker.DeclToWire(decl)
	if err != nil {
		return nil, nil, fmt.Errorf("validate declaration: %v: %w", err, ErrRejected)
	}
	s, wid, err := e.lockAndCheck(ctx)
	if err != nil {
		return nil, nil, err
	}
	defer s.mu.Unlock()

	wireDecl["cmd"] = "add_decl"
	wireDecl["envHandle"] = wid
	wireDecl["policy"] = policyWire(policy)

	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp wireDeclResp
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, wireDecl, &resp); err != nil {
		return nil, nil, s.mapRPCError(ctx, budgetTimeout, err)
	}
	info, err := s.handleDeclResponse(&resp, policy)
	if err != nil {
		return nil, info, err
	}
	if resp.EnvHandle == 0 {
		return nil, info, fmt.Errorf("add declaration: missing new environment handle")
	}
	s.nextEnvSeq++
	child := &Env{
		session:  s,
		id:       s.nextEnvSeq,
		workerID: resp.EnvHandle,
		gen:      s.gen,
	}
	s.envs[child.id] = child
	return child, info, nil
}

// DefineTheorem elaborates propSrc and `by <proofSrc>`, kernel-checks the
// resulting theorem named name under policy, and returns a new isolated child
// *Env containing it. On any failure, neither e nor any sibling branch sees
// the theorem.
func (e *Env) DefineTheorem(ctx context.Context, name expr.Name, propSrc, proofSrc string, policy AxiomPolicy) (*Env, *DeclInfo, error) {
	if name.IsAnonymous() {
		return nil, nil, fmt.Errorf("define theorem with anonymous name: %w", ErrRejected)
	}
	nameCS, err := proofworker.NameToComponents(name)
	if err != nil {
		return nil, nil, fmt.Errorf("define theorem name %s: %v: %w", name, err, ErrRejected)
	}
	if strings.TrimSpace(propSrc) == "" {
		return nil, nil, fmt.Errorf("define theorem %s with empty proposition: %w", name, ErrRejected)
	}
	if strings.TrimSpace(proofSrc) == "" {
		return nil, nil, fmt.Errorf("define theorem %s with empty proof: %w", name, ErrRejected)
	}

	s, wid, err := e.lockAndCheck(ctx)
	if err != nil {
		return nil, nil, err
	}
	defer s.mu.Unlock()

	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp wireDeclResp
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, map[string]any{
		"cmd":       "define_theorem",
		"envHandle": wid,
		"name":      nameCS,
		"prop":      propSrc,
		"proof":     proofSrc,
		"policy":    policyWire(policy),
	}, &resp); err != nil {
		return nil, nil, s.mapRPCError(ctx, budgetTimeout, err)
	}
	info, err := s.handleDeclResponse(&resp, policy)
	if err != nil {
		return nil, info, err
	}
	if resp.EnvHandle == 0 {
		return nil, info, fmt.Errorf("define theorem %s: missing new environment handle", name)
	}
	s.nextEnvSeq++
	child := &Env{
		session:  s,
		id:       s.nextEnvSeq,
		workerID: resp.EnvHandle,
		gen:      s.gen,
	}
	s.envs[child.id] = child
	return child, info, nil
}

// A declaration reply may carry axioms both on the result and in its
// nested declaration. Neither list can override restrictions on the other.
func (r *wireDeclResp) axioms() []string {
	axs := slices.Clone(r.Axioms)
	if r.Info != nil {
		axs = append(axs, r.Info.Axioms...)
	}
	slices.Sort(axs)
	return slices.Compact(axs)
}

func (s *Session) handleDeclResponse(resp *wireDeclResp, policy AxiomPolicy) (*DeclInfo, error) {
	if resp.Stale {
		return nil, fmt.Errorf("%s: %w", resp.Error, ErrStaleHandle)
	}
	var info *DeclInfo
	if resp.Info != nil {
		decoded, err := s.decodeDeclInfo(resp.Info)
		if err != nil {
			return nil, err
		}
		info = decoded
		info.Diagnostics = slices.Clone(resp.Diagnostics)
	} else if resp.OK {
		decoded, err := s.decodeDeclInfo(resp)
		if err != nil {
			return nil, err
		}
		info = decoded
	}

	axs := resp.axioms()
	if info != nil {
		info.Axioms = axs
	}
	if resp.Code == "has_sorry" || slices.Contains(axs, "sorryAx") {
		return info, fmt.Errorf("declaration depends on sorryAx: %w", ErrHasSorry)
	}
	if resp.Code == "not_complete" {
		return info, fmt.Errorf("%s: %w", resp.Error, ErrNotComplete)
	}
	if resp.Code == "policy_violation" {
		return info, fmt.Errorf("%s: %w", resp.Error, ErrPolicyViolation)
	}
	if !resp.OK {
		return info, fmt.Errorf("%s: %w", resp.Error, ErrRejected)
	}
	if err := policy.Check(info.Axioms); err != nil {
		return info, fmt.Errorf("%v: %w", err, ErrPolicyViolation)
	}
	return info, nil
}

// StartGoal elaborates stmt as a Lean goal in e and returns the root saved state.
func (e *Env) StartGoal(ctx context.Context, stmt string) (State, error) {
	return e.StartTheorem(ctx, "", stmt)
}

// StartTheorem executes optional Lean header commands in headerSrc against e's
// environment and opens a tactic goal for stmt.
func (e *Env) StartTheorem(ctx context.Context, headerSrc, stmt string) (State, error) {
	s, wid, err := e.lockAndCheck(ctx)
	if err != nil {
		return State{}, err
	}
	defer s.mu.Unlock()

	if len(s.handles) >= s.budget.MaxStates {
		return State{}, fmt.Errorf("live state limit %d reached: %w", s.budget.MaxStates, ErrBudgetExceeded)
	}

	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp struct {
		OK          bool                      `json:"ok"`
		Stale       bool                      `json:"stale"`
		Handle      uint64                    `json:"handle"`
		Goals       []Goal                    `json:"goals"`
		Complete    bool                      `json:"complete"`
		HasSorry    bool                      `json:"hasSorry"`
		LevelParams [][]proofworker.Component `json:"levelParams"`
		Statement   proofworker.Expr          `json:"statement"`
		Diagnostics []Diagnostic              `json:"diagnostics"`
		Error       string                    `json:"error"`
	}
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, map[string]any{
		"cmd":       "start_goal",
		"envHandle": wid,
		"header":    headerSrc,
		"stmt":      stmt,
	}, &resp); err != nil {
		return State{}, s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		if resp.Stale {
			return State{}, fmt.Errorf("start goal: %s: %w", resp.Error, ErrStaleHandle)
		}
		return State{}, fmt.Errorf("start goal: %s: %w", resp.Error, ErrRejected)
	}
	lps, err := proofworker.NamesFromComponents(resp.LevelParams)
	if err != nil {
		return State{}, fmt.Errorf("start goal level params: %w", err)
	}
	stmtAST, err := resp.Statement.ToAST(lps)
	if err != nil {
		return State{}, fmt.Errorf("decode goal statement: %w", err)
	}
	stmtID, err := expr.CanonicalHash(stmtAST, lps)
	if err != nil {
		return State{}, fmt.Errorf("hash initial statement: %w", err)
	}

	id := s.newStateIDLocked()
	h := &handleMeta{
		workerID:    resp.Handle,
		envWorkerID: wid,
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

// FindLemmas searches declarations visible in e, returning only lemmas that
// pass query.Policy (defaulting to CoreAxiomPolicy) and excluding query.ExcludeNames.
func (e *Env) FindLemmas(ctx context.Context, query LemmaQuery) ([]LemmaHit, error) {
	policy := CoreAxiomPolicy()
	if query.Policy != nil {
		policy = *query.Policy
	}

	var goalWire proofworker.Expr
	var lpCS [][]proofworker.Component
	if query.GoalExpr != nil {
		var err error
		goalWire, lpCS, err = encodeClosedArg(query.GoalExpr, query.LevelParams)
		if err != nil {
			return nil, fmt.Errorf("find lemmas goalExpr: %v: %w", err, ErrRejected)
		}
	}

	s, wid, err := e.lockAndCheck(ctx)
	if err != nil {
		return nil, err
	}
	defer s.mu.Unlock()

	limit := query.Limit
	if limit <= 0 {
		limit = 10
	}

	payload := map[string]any{
		"cmd":           "find_lemmas",
		"envHandle":     wid,
		"goalTarget":    query.GoalTarget,
		"hyps":          query.Hyps,
		"headConst":     query.HeadConst,
		"requireConsts": query.RequireConsts,
		"excludeNames":  query.ExcludeNames,
		"includeDefs":   query.IncludeDefs,
		"limit":         limit,
		"policy":        policyWire(policy),
	}
	if len(goalWire) > 0 {
		payload["goalExpr"] = goalWire
		payload["goalLevelParams"] = lpCS
	}

	reqCtx, cancel, budgetTimeout := s.requestCtx(ctx, s.budget.Timeout)
	defer cancel()

	var resp struct {
		OK    bool   `json:"ok"`
		Stale bool   `json:"stale"`
		Error string `json:"error"`
		Hits  []struct {
			Name       []proofworker.Component `json:"name"`
			Module     string                  `json:"module"`
			Kind       string                  `json:"kind"`
			PrettyType string                  `json:"prettyType"`
			Type       proofworker.Expr        `json:"type"`
			Axioms     []string                `json:"axioms"`
			Score      float64                 `json:"score"`
			Matched    []string                `json:"matched"`
		} `json:"hits"`
	}
	if err := s.exchangeLocked(reqCtx, s.budget.MaxOutputBytes, payload, &resp); err != nil {
		return nil, s.mapRPCError(ctx, budgetTimeout, err)
	}
	if !resp.OK {
		if resp.Stale {
			return nil, fmt.Errorf("find lemmas: %s: %w", resp.Error, ErrStaleHandle)
		}
		return nil, fmt.Errorf("find lemmas: %s: %w", resp.Error, ErrRejected)
	}

	excluded := make(map[string]bool, len(query.ExcludeNames))
	for _, ex := range query.ExcludeNames {
		if ex != "" {
			excluded[ex] = true
		}
	}

	out := make([]LemmaHit, 0, len(resp.Hits))
	for _, h := range resp.Hits {
		name, err := proofworker.NameFromComponents(h.Name)
		if err != nil || name.IsAnonymous() {
			continue
		}
		if excluded[name.String()] {
			continue
		}
		if err := policy.Check(h.Axioms); err != nil {
			continue
		}
		// Decode type AST when universe params are self-contained or monomorphic.
		var tyAST expr.Expr
		if len(h.Type) > 0 {
			tyAST, _ = h.Type.ToAST(nil)
		}
		out = append(out, LemmaHit{
			Name:       name,
			Module:     h.Module,
			Kind:       h.Kind,
			PrettyType: h.PrettyType,
			Type:       tyAST,
			Axioms:     slices.Clone(h.Axioms),
			Score:      h.Score,
			Matched:    slices.Clone(h.Matched),
		})
	}
	return out, nil
}

func encodeClosedArg(x expr.Expr, levelParams []expr.Name) (proofworker.Expr, [][]proofworker.Component, error) {
	wireExpr, err := proofworker.ExprFromAST(x, levelParams)
	if err != nil {
		return nil, nil, err
	}
	lpCS, err := proofworker.NamesToComponents(levelParams)
	if err != nil {
		return nil, nil, err
	}
	return wireExpr, lpCS, nil
}

func evalModeStrings(opts EvalOptions) (mode, reducibility string, err error) {
	switch opts.Mode {
	case ModeKernel:
		mode = "kernel"
	case ModeMeta:
		mode = "meta"
	default:
		return "", "", fmt.Errorf("invalid eval mode %d: %w", opts.Mode, ErrRejected)
	}
	switch opts.Reducibility {
	case ReducibleDefault:
		reducibility = "default"
	case ReducibleOnly:
		reducibility = "reducible"
	case ReducibleAll:
		reducibility = "all"
	case ReducibleOpaque:
		reducibility = "opaque"
	default:
		return "", "", fmt.Errorf("invalid reducibility %d: %w", opts.Reducibility, ErrRejected)
	}
	return mode, reducibility, nil
}

func policyWire(p AxiomPolicy) map[string]any {
	return map[string]any{
		"allowCore":     p.AllowCore,
		"allowCompiler": p.AllowCompiler,
		"allowCustom":   p.AllowCustom,
	}
}
