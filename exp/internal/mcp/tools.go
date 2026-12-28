package mcp

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"path/filepath"
	"slices"
	"strings"

	"github.com/tmc/golean/editor"
	"github.com/tmc/golean/exp/challenge"
	"github.com/tmc/golean/exp/internal/axioms"
	"github.com/tmc/golean/exp/proofstate"
	"github.com/tmc/golean/exp/prooftrace"
	"github.com/tmc/golean/exp/search"
	"github.com/tmc/golean/exp/synthesis"
	"github.com/tmc/golean/toolchain"
)

func (s *Server) toolDefs() []Tool {
	// Deterministically sorted by tool name. Read-only on disk; zero shell or file-write tools.
	return []Tool{
		{
			Name: "lean_candidates",
			Description: "Rank lemmas via exp/search and test them on disposable proofstate forks via search.VerifyCandidates, " +
				"or check structured synthesis.Candidate kernel terms via synthesis.Checker (loadExts := false) under axioms.AxiomPolicy. " +
				"Read-only within workspace root. Evidence kind: 'kernel_verified' when verified by independent replay or synthesis.Checker, otherwise 'tactic_provisional'.",
			InputSchema: map[string]any{
				"type":                 "object",
				"additionalProperties": false,
				"properties": map[string]any{
					"state_id":              map[string]any{"type": "string", "description": "Existing proofstate handle for search + disposable-fork trial."},
					"project":               map[string]any{"type": "string", "description": "Optional project directory inside workspace root."},
					"modules":               map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"goal_target":           map[string]any{"type": "string", "description": "Optional goal target override for ranking."},
					"hyps":                  map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"head_const":            map[string]any{"type": "string"},
					"require_consts":        map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"exclude_names":         map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"exclude_axioms":        map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"mode":                  map[string]any{"type": "string", "enum": []string{"structural", "name"}},
					"templates":             map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"extra_tactics":         map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"max_candidates":        map[string]any{"type": "integer", "minimum": 1, "maximum": 50},
					"try_all_candidates":    map[string]any{"type": "boolean"},
					"keep_winner_handle":    map[string]any{"type": "boolean"},
					"max_heartbeats":        map[string]any{"type": "integer", "minimum": 1},
					"candidates":            map[string]any{"type": "array", "description": "Structured synthesis.Candidate kernel terms checked via synthesis.Checker (loadExts := false)."},
					"allow_compiler_axioms": map[string]any{"type": "boolean"},
					"allow_custom_axioms":   map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"timeout_ms":            map[string]any{"type": "integer", "minimum": 1},
				},
			},
		},
		{
			Name: "lean_challenge",
			Description: "Run bounded refutation or paired clean-vs-mutation control checks via exp/challenge " +
				"(left_cancel, guarded_bitvec, predictive, equality, paired_controls). Pure read-only in-memory evaluation. " +
				"Evidence kind: 'challenge' (bounded refutation / control check, not kernel verification).",
			InputSchema: map[string]any{
				"type":                 "object",
				"additionalProperties": false,
				"required":             []string{"kind"},
				"properties": map[string]any{
					"kind":                 map[string]any{"type": "string", "enum": []string{"left_cancel", "guarded_bitvec", "predictive", "equality", "paired_controls"}},
					"max_size":             map[string]any{"type": "integer", "minimum": 1, "maximum": 4},
					"require_surjective_g": map[string]any{"type": "boolean"},
					"preset":               map[string]any{"type": "string", "enum": []string{"midpoint", "midpoint_unguarded", "vacuous_guard"}},
					"pairs":                map[string]any{"type": "array", "items": map[string]any{"type": "array", "items": map[string]any{"type": "integer"}, "minItems": 2, "maxItems": 2}},
					"system":               map[string]any{"type": "string", "enum": []string{"fork", "hidden"}},
					"custom_system":        map[string]any{"type": "object"},
					"s1":                   map[string]any{"type": "integer", "minimum": 0},
					"s2":                   map[string]any{"type": "integer", "minimum": 0},
					"trace":                map[string]any{"type": "array", "items": map[string]any{"type": "boolean"}},
					"tables":               map[string]any{"type": "object"},
					"lhs_path":             map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"rhs_path":             map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"mutate_decode0":       map[string]any{"type": "boolean"},
					"timeout_ms":           map[string]any{"type": "integer", "minimum": 1},
				},
			},
		},
		{
			Name: "lean_check",
			Description: "Submit an in-memory versioned unsaved Lean buffer to editor.Session (LSP) for a file path inside the trusted workspace root. " +
				"Does not write to disk. Evidence kind: 'editor' (advisory: true, kernel_verified: false — NEVER kernel proof evidence).",
			InputSchema: map[string]any{
				"type":                 "object",
				"additionalProperties": false,
				"required":             []string{"file", "text"},
				"properties": map[string]any{
					"file":    map[string]any{"type": "string", "description": "Lean file path within trusted workspace root."},
					"text":    map[string]any{"type": "string", "description": "Full unsaved buffer contents."},
					"version": map[string]any{"type": "integer", "minimum": 1, "description": "Monotonically increasing buffer version (auto-incremented if omitted)."},
					"cursor": map[string]any{
						"type":                 "object",
						"additionalProperties": false,
						"properties": map[string]any{
							"line":      map[string]any{"type": "integer", "minimum": 0},
							"character": map[string]any{"type": "integer", "minimum": 0},
						},
					},
					"timeout_ms": map[string]any{"type": "integer", "minimum": 1},
				},
			},
		},
		{
			Name: "lean_export",
			Description: "Export structured Lean kernel declaration records via exp/synthesis.Export (read-only, loadExts := false), " +
				"bounded by limit and optional filters. Evidence kind: 'index'.",
			InputSchema: map[string]any{
				"type":                 "object",
				"additionalProperties": false,
				"properties": map[string]any{
					"project":      map[string]any{"type": "string", "description": "Optional project directory inside workspace root."},
					"modules":      map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"types_only":   map[string]any{"type": "boolean"},
					"internal":     map[string]any{"type": "boolean"},
					"name":         map[string]any{"type": "string"},
					"name_prefix":  map[string]any{"type": "string"},
					"module":       map[string]any{"type": "string"},
					"kind":         map[string]any{"type": "string"},
					"include_expr": map[string]any{"type": "boolean", "description": "Include full postorder Expr DAG nodes in returned records."},
					"limit":        map[string]any{"type": "integer", "minimum": 1, "maximum": 500},
					"timeout_ms":   map[string]any{"type": "integer", "minimum": 1},
				},
			},
		},
		{
			Name: "lean_fork",
			Description: "Fork/checkpoint an existing proofstate handle via proofstate.Session.Fork, returning an independent state_id. " +
				"Trust boundary: trusted local workspace tactic worker. Evidence kind: 'tactic_provisional' (kernel_verified: false).",
			InputSchema: map[string]any{
				"type":                 "object",
				"additionalProperties": false,
				"required":             []string{"state_id"},
				"properties": map[string]any{
					"state_id":   map[string]any{"type": "string"},
					"timeout_ms": map[string]any{"type": "integer", "minimum": 1},
				},
			},
		},
		{
			Name: "lean_goals",
			Description: "Open a new proof goal (StartGoal/StartTheorem) in a pooled proofstate.Session OR inspect goals and local hypotheses of an existing state_id. " +
				"Trust boundary: trusted local workspace tactic worker. Evidence kind: 'tactic_provisional' (kernel_verified: false until independently verified via lean_verify).",
			InputSchema: map[string]any{
				"type":                 "object",
				"additionalProperties": false,
				"properties": map[string]any{
					"state_id":       map[string]any{"type": "string", "description": "Existing state_id to inspect (mutually exclusive with opening a new statement)."},
					"statement":      map[string]any{"type": "string", "description": "Lean proposition/goal type to open."},
					"header":         map[string]any{"type": "string", "description": "Optional Lean header commands elaborated before statement via StartTheorem."},
					"project":        map[string]any{"type": "string", "description": "Optional project directory inside workspace root."},
					"modules":        map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"options":        map[string]any{"type": "object", "additionalProperties": map[string]any{"type": "string"}},
					"source_version": map[string]any{"type": "string"},
					"timeout_ms":     map[string]any{"type": "integer", "minimum": 1},
				},
			},
		},
		{
			Name: "lean_release",
			Description: "Release one or more proofstate state_id handles and/or close pooled proofstate, editor, or checker sessions. " +
				"Released handles become stale and cannot be reused. Evidence kind: 'tactic_provisional'.",
			InputSchema: map[string]any{
				"type":                 "object",
				"additionalProperties": false,
				"properties": map[string]any{
					"state_id":      map[string]any{"type": "string"},
					"state_ids":     map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"session_id":    map[string]any{"type": "string"},
					"close_session": map[string]any{"type": "boolean"},
					"editor_file":   map[string]any{"type": "string"},
					"close_all":     map[string]any{"type": "boolean"},
					"timeout_ms":    map[string]any{"type": "integer", "minimum": 1},
				},
			},
		},
		{
			Name: "lean_search",
			Description: "Search built Lean declarations via leanindex.Capture + exp/search.Index (cached by project build/source digest, invalidated on change). " +
				"Read-only within workspace root. Evidence kind: 'index'.",
			InputSchema: map[string]any{
				"type":                 "object",
				"additionalProperties": false,
				"properties": map[string]any{
					"project":          map[string]any{"type": "string", "description": "Optional project directory inside workspace root."},
					"modules":          map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"goal_target":      map[string]any{"type": "string"},
					"hyps":             map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"head_const":       map[string]any{"type": "string"},
					"require_consts":   map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"exclude_names":    map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"exclude_axioms":   map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"imported_modules": map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"mode":             map[string]any{"type": "string", "enum": []string{"structural", "name"}},
					"limit":            map[string]any{"type": "integer", "minimum": 1, "maximum": 200},
					"timeout_ms":       map[string]any{"type": "integer", "minimum": 1},
				},
			},
		},
		{
			Name: "lean_try",
			Description: "Apply one tactic (Try) or multiple sibling-isolated tactics (TryMany) to an existing proofstate state_id under bounded heartbeats and timeout. " +
				"Trust boundary: trusted local workspace tactic worker. Evidence kind: 'tactic_provisional' (kernel_verified: false; call lean_verify for kernel evidence).",
			InputSchema: map[string]any{
				"type":                 "object",
				"additionalProperties": false,
				"required":             []string{"state_id"},
				"properties": map[string]any{
					"state_id":       map[string]any{"type": "string"},
					"tactic":         map[string]any{"type": "string"},
					"tactics":        map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"max_heartbeats": map[string]any{"type": "integer", "minimum": 1},
					"max_rec_depth":  map[string]any{"type": "integer", "minimum": 1},
					"timeout_ms":     map[string]any{"type": "integer", "minimum": 1},
				},
			},
		},
		{
			Name: "lean_verify",
			Description: "Independently verify a completed proofstate handle (proofstate.VerifyReplay) or a standalone tactic script (prooftrace.Replay) " +
				"using a fresh Lean process + exp/synthesis.Checker (loadExts := false) + axioms.CoreAxiomPolicy (checking statement identity, zero sorryAx, and allowed axioms). " +
				"Evidence kind: 'kernel_verified'.",
			InputSchema: map[string]any{
				"type":                 "object",
				"additionalProperties": false,
				"properties": map[string]any{
					"state_id":              map[string]any{"type": "string", "description": "Completed proofstate handle to verify via VerifyReplay."},
					"project":               map[string]any{"type": "string", "description": "Optional project directory inside workspace root (for script replay)."},
					"modules":               map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"header":                map[string]any{"type": "string"},
					"statement":             map[string]any{"type": "string", "description": "Statement to replay via prooftrace.Replay when state_id is omitted."},
					"script":                map[string]any{"type": "array", "items": map[string]any{"type": "string"}, "description": "Tactic steps to replay when state_id is omitted."},
					"expected_statement_id": map[string]any{"type": "string"},
					"options":               map[string]any{"type": "object", "additionalProperties": map[string]any{"type": "string"}},
					"allow_compiler_axioms": map[string]any{"type": "boolean"},
					"allow_custom_axioms":   map[string]any{"type": "array", "items": map[string]any{"type": "string"}},
					"timeout_ms":            map[string]any{"type": "integer", "minimum": 1},
				},
			},
		},
	}
}

func (s *Server) callTool(ctx context.Context, params CallToolParams) (CallToolResult, *RPCError) {
	switch params.Name {
	case "lean_check":
		return s.toolLeanCheck(ctx, params.Arguments), nil
	case "lean_goals":
		return s.toolLeanGoals(ctx, params.Arguments), nil
	case "lean_fork":
		return s.toolLeanFork(ctx, params.Arguments), nil
	case "lean_try":
		return s.toolLeanTry(ctx, params.Arguments), nil
	case "lean_release":
		return s.toolLeanRelease(ctx, params.Arguments), nil
	case "lean_search":
		return s.toolLeanSearch(ctx, params.Arguments), nil
	case "lean_export":
		return s.toolLeanExport(ctx, params.Arguments), nil
	case "lean_candidates":
		return s.toolLeanCandidates(ctx, params.Arguments), nil
	case "lean_challenge":
		return s.toolLeanChallenge(ctx, params.Arguments), nil
	case "lean_verify":
		return s.toolLeanVerify(ctx, params.Arguments), nil
	default:
		return CallToolResult{}, &RPCError{
			Code:    CodeInvalidParams,
			Message: fmt.Sprintf("unknown tool: %s", params.Name),
		}
	}
}

func buildAxiomPolicy(allowCompiler bool, allowCustom []string) axioms.AxiomPolicy {
	p := axioms.CoreAxiomPolicy()
	p.AllowCompiler = allowCompiler
	if len(allowCustom) > 0 {
		p.AllowCustom = slices.Clone(allowCustom)
	}
	return p
}

// 1. lean_check — advisory editor.Session diagnostics.
func (s *Server) toolLeanCheck(ctx context.Context, rawArgs json.RawMessage) CallToolResult {
	var args struct {
		File      string           `json:"file"`
		Text      string           `json:"text"`
		Version   int              `json:"version"`
		Cursor    *editor.Position `json:"cursor"`
		TimeoutMS int              `json:"timeout_ms"`
	}
	if err := decodeStrictJSON(rawArgs, &args); err != nil {
		return s.toolError(EvidenceEditor, err)
	}
	if strings.TrimSpace(args.File) == "" {
		return s.toolError(EvidenceEditor, errors.New("file is required"))
	}

	filePath, err := s.resolvePath(args.File, false, false)
	if err != nil {
		return s.toolError(EvidenceEditor, err)
	}
	// Ensure the Lean project root discovered for this file stays within Root.
	projRoot, err := toolchain.Find(filepath.Dir(filePath))
	if err != nil {
		return s.toolError(EvidenceEditor, fmt.Errorf("find Lean project for %q: %w", args.File, err))
	}
	realProjRoot, err := filepath.EvalSymlinks(projRoot)
	if err != nil {
		return s.toolError(EvidenceEditor, fmt.Errorf("resolve Lean project root: %w", err))
	}
	if !isWithinRoot(s.root, realProjRoot) {
		return s.toolError(EvidenceEditor, fmt.Errorf("Lean project root for %q escapes trusted workspace root", args.File))
	}

	callCtx, cancel, _ := s.callContext(ctx, args.TimeoutMS)
	defer cancel()

	me, err := s.getOrOpenEditorSession(callCtx, filePath)
	if err != nil {
		return s.toolError(EvidenceEditor, err)
	}

	me.mu.Lock()
	version := args.Version
	if version <= 0 {
		version = me.lastVersion + 1
	} else if version <= me.lastVersion {
		me.mu.Unlock()
		return s.toolError(EvidenceEditor, fmt.Errorf("buffer version %d must be greater than last version %d", version, me.lastVersion))
	}
	report, err := me.sess.Check(callCtx, version, args.Text, args.Cursor)
	if err != nil {
		me.mu.Unlock()
		// editor.Session closes itself on Check failure; drop from pool so next call reopens cleanly.
		s.dropEditorSession(filePath, me)
		return s.toolError(EvidenceEditor, fmt.Errorf("editor check: %w", err))
	}
	me.lastVersion = version
	me.mu.Unlock()

	errCount, warnCount := 0, 0
	for _, d := range report.Diagnostics {
		switch d.Severity {
		case 1:
			errCount++
		case 2:
			warnCount++
		}
	}

	payload := map[string]any{
		"evidence_kind":   string(EvidenceEditor),
		"advisory":        true,
		"kernel_verified": false,
		"file":            s.relPath(filePath),
		"version":         report.Version,
		"diagnostics":     report.Diagnostics,
		"error_count":     errCount,
		"warning_count":   warnCount,
	}
	if len(report.Goals) > 0 {
		var goalsVal any
		if json.Unmarshal(report.Goals, &goalsVal) == nil {
			payload["goals"] = goalsVal
		}
	}
	return s.packageToolResult(EvidenceEditor, payload, false)
}

// 2. lean_goals — open a new goal or inspect an existing state_id.
func (s *Server) toolLeanGoals(ctx context.Context, rawArgs json.RawMessage) CallToolResult {
	var args struct {
		StateID       string            `json:"state_id"`
		Statement     string            `json:"statement"`
		Header        string            `json:"header"`
		Project       string            `json:"project"`
		Modules       []string          `json:"modules"`
		Options       map[string]string `json:"options"`
		SourceVersion string            `json:"source_version"`
		TimeoutMS     int               `json:"timeout_ms"`
	}
	if err := decodeStrictJSON(rawArgs, &args); err != nil {
		return s.toolError(EvidenceTacticProvisional, err)
	}

	callCtx, cancel, _ := s.callContext(ctx, args.TimeoutMS)
	defer cancel()

	// Inspect existing state handle.
	if args.StateID != "" {
		if strings.TrimSpace(args.Statement) != "" {
			return s.toolError(EvidenceTacticProvisional, errors.New("specify either state_id or statement, not both"))
		}
		sid := proofstate.StateID(args.StateID)
		ms, err := s.lookupStateSession(sid)
		if err != nil {
			return s.toolError(EvidenceTacticProvisional, err)
		}
		st, err := ms.sess.Goals(callCtx, sid)
		if err != nil {
			return s.toolError(EvidenceTacticProvisional, fmt.Errorf("inspect goals: %w", err))
		}
		return s.packageToolResult(EvidenceTacticProvisional, statePayload(ms.id, st), false)
	}

	// Open a new goal.
	if strings.TrimSpace(args.Statement) == "" {
		return s.toolError(EvidenceTacticProvisional, errors.New("statement or state_id is required"))
	}
	projDir, err := s.resolveProjectDir(args.Project)
	if err != nil {
		return s.toolError(EvidenceTacticProvisional, err)
	}

	s.mu.Lock()
	if err := s.reserveStatesLocked(1); err != nil {
		s.mu.Unlock()
		return s.toolError(EvidenceTacticProvisional, err)
	}
	s.mu.Unlock()

	reserved := true
	releaseReservation := func() {
		if reserved {
			s.mu.Lock()
			s.pendingStates--
			s.mu.Unlock()
			reserved = false
		}
	}
	defer releaseReservation()

	ms, err := s.getOrOpenProofSession(callCtx, projDir, args.Modules, args.Options, args.SourceVersion)
	if err != nil {
		return s.toolError(EvidenceTacticProvisional, err)
	}

	var st proofstate.State
	if strings.TrimSpace(args.Header) != "" {
		st, err = ms.sess.StartTheorem(callCtx, args.Header, args.Statement)
	} else {
		st, err = ms.sess.StartGoal(callCtx, args.Statement)
	}
	if err != nil {
		return s.toolError(EvidenceTacticProvisional, fmt.Errorf("start goal: %w", err))
	}

	s.mu.Lock()
	s.pendingStates--
	reserved = false
	if s.closed {
		s.mu.Unlock()
		return s.toolError(EvidenceTacticProvisional, errors.New("server is closed"))
	}
	ms.handles[st.ID] = struct{}{}
	s.stateToSession[st.ID] = ms
	s.mu.Unlock()

	return s.packageToolResult(EvidenceTacticProvisional, statePayload(ms.id, st), false)
}

func statePayload(sessionID string, st proofstate.State) map[string]any {
	return map[string]any{
		"evidence_kind":   string(EvidenceTacticProvisional),
		"kernel_verified": false,
		"session_id":      sessionID,
		"state_id":        string(st.ID),
		"parent":          string(st.Parent),
		"depth":           st.Depth,
		"complete":        st.Complete,
		"has_sorry":       st.HasSorry,
		"goal_count":      len(st.Goals),
		"goals":           st.Goals,
		"binding":         st.Binding,
	}
}

// 3. lean_fork — checkpoint/fork an existing state_id.
func (s *Server) toolLeanFork(ctx context.Context, rawArgs json.RawMessage) CallToolResult {
	var args struct {
		StateID   string `json:"state_id"`
		TimeoutMS int    `json:"timeout_ms"`
	}
	if err := decodeStrictJSON(rawArgs, &args); err != nil {
		return s.toolError(EvidenceTacticProvisional, err)
	}
	sid := proofstate.StateID(args.StateID)
	ms, err := s.lookupStateSession(sid)
	if err != nil {
		return s.toolError(EvidenceTacticProvisional, err)
	}

	s.mu.Lock()
	if err := s.reserveStatesLocked(1); err != nil {
		s.mu.Unlock()
		return s.toolError(EvidenceTacticProvisional, err)
	}
	s.mu.Unlock()

	callCtx, cancel, _ := s.callContext(ctx, args.TimeoutMS)
	defer cancel()

	newID, err := ms.sess.Fork(callCtx, sid)
	s.mu.Lock()
	s.pendingStates--
	if err == nil && !s.closed {
		ms.handles[newID] = struct{}{}
		s.stateToSession[newID] = ms
	}
	s.mu.Unlock()
	if err != nil {
		return s.toolError(EvidenceTacticProvisional, fmt.Errorf("fork state: %w", err))
	}

	return s.packageToolResult(EvidenceTacticProvisional, map[string]any{
		"evidence_kind":   string(EvidenceTacticProvisional),
		"kernel_verified": false,
		"session_id":      ms.id,
		"parent_state_id": string(sid),
		"state_id":        string(newID),
	}, false)
}

// 4. lean_try — apply one or many tactics to state_id with bounded budget.
func (s *Server) toolLeanTry(ctx context.Context, rawArgs json.RawMessage) CallToolResult {
	var args struct {
		StateID       string   `json:"state_id"`
		Tactic        string   `json:"tactic"`
		Tactics       []string `json:"tactics"`
		MaxHeartbeats uint64   `json:"max_heartbeats"`
		MaxRecDepth   uint32   `json:"max_rec_depth"`
		TimeoutMS     int      `json:"timeout_ms"`
	}
	if err := decodeStrictJSON(rawArgs, &args); err != nil {
		return s.toolError(EvidenceTacticProvisional, err)
	}
	sid := proofstate.StateID(args.StateID)
	ms, err := s.lookupStateSession(sid)
	if err != nil {
		return s.toolError(EvidenceTacticProvisional, err)
	}

	hasSingle := strings.TrimSpace(args.Tactic) != ""
	hasMany := len(args.Tactics) > 0
	if !hasSingle && !hasMany {
		return s.toolError(EvidenceTacticProvisional, errors.New("tactic or tactics is required"))
	}
	if hasSingle && hasMany {
		return s.toolError(EvidenceTacticProvisional, errors.New("specify either tactic or tactics, not both"))
	}

	reserveCount := 1
	if hasMany {
		reserveCount = len(args.Tactics)
	}
	s.mu.Lock()
	if err := s.reserveStatesLocked(reserveCount); err != nil {
		s.mu.Unlock()
		return s.toolError(EvidenceTacticProvisional, err)
	}
	s.mu.Unlock()

	callCtx, cancel, dur := s.callContext(ctx, args.TimeoutMS)
	defer cancel()

	effHB := s.capHeartbeats(args.MaxHeartbeats)
	budget := proofstate.Budget{
		MaxHeartbeats: effHB,
		MaxRecDepth:   args.MaxRecDepth,
		Timeout:       dur,
	}

	var results []proofstate.StepResult
	if hasMany {
		results, err = ms.sess.TryMany(callCtx, sid, args.Tactics, budget)
	} else {
		var single proofstate.StepResult
		single, err = ms.sess.Try(callCtx, sid, args.Tactic, budget)
		if err == nil {
			results = []proofstate.StepResult{single}
		}
	}

	s.mu.Lock()
	s.pendingStates -= reserveCount
	if err == nil && !s.closed {
		for _, r := range results {
			if r.State != nil && r.State.ID != "" {
				ms.handles[r.State.ID] = struct{}{}
				s.stateToSession[r.State.ID] = ms
			}
		}
	}
	s.mu.Unlock()

	if err != nil {
		return s.toolError(EvidenceTacticProvisional, fmt.Errorf("try tactic: %w", err))
	}

	steps := make([]map[string]any, len(results))
	closedCount, progressCount := 0, 0
	for i, r := range results {
		outcome := prooftrace.ClassifyStep(r)
		closed := r.State != nil && r.State.Complete && !r.State.HasSorry
		if closed {
			closedCount++
		}
		if r.Progress {
			progressCount++
		}
		entry := map[string]any{
			"tactic":          r.Tactic,
			"ok":              r.OK,
			"outcome":         string(outcome),
			"progress":        r.Progress,
			"closed":          closed,
			"heartbeats":      r.Heartbeats,
			"elapsed_ms":      float64(r.Elapsed.Microseconds()) / 1000.0,
			"budget_exceeded": r.BudgetExceeded,
		}
		if len(r.Diagnostics) > 0 {
			entry["diagnostics"] = r.Diagnostics
		}
		if r.Error != "" {
			entry["error"] = r.Error
		}
		if r.State != nil {
			entry["state_id"] = string(r.State.ID)
			entry["complete"] = r.State.Complete
			entry["has_sorry"] = r.State.HasSorry
			entry["goal_count"] = len(r.State.Goals)
			entry["goals"] = r.State.Goals
		}
		steps[i] = entry
	}

	return s.packageToolResult(EvidenceTacticProvisional, map[string]any{
		"evidence_kind":            string(EvidenceTacticProvisional),
		"kernel_verified":          false,
		"session_id":               ms.id,
		"parent_state_id":          string(sid),
		"effective_max_heartbeats": effHB,
		"closed_count":             closedCount,
		"progress_count":           progressCount,
		"steps":                    steps,
	}, false)
}

// 5. lean_release — release state handles or close sessions.
func (s *Server) toolLeanRelease(ctx context.Context, rawArgs json.RawMessage) CallToolResult {
	var args struct {
		StateID      string   `json:"state_id"`
		StateIDs     []string `json:"state_ids"`
		SessionID    string   `json:"session_id"`
		CloseSession bool     `json:"close_session"`
		EditorFile   string   `json:"editor_file"`
		CloseAll     bool     `json:"close_all"`
		TimeoutMS    int      `json:"timeout_ms"`
	}
	if err := decodeStrictJSON(rawArgs, &args); err != nil {
		return s.toolError(EvidenceTacticProvisional, err)
	}

	ids := make([]proofstate.StateID, 0, len(args.StateIDs)+1)
	if args.StateID != "" {
		ids = append(ids, proofstate.StateID(args.StateID))
	}
	for _, id := range args.StateIDs {
		if id != "" {
			ids = append(ids, proofstate.StateID(id))
		}
	}
	if len(ids) == 0 && args.SessionID == "" && args.EditorFile == "" && !args.CloseAll {
		return s.toolError(EvidenceTacticProvisional, errors.New("specify state_id, state_ids, session_id, editor_file, or close_all"))
	}

	callCtx, cancel, _ := s.callContext(ctx, args.TimeoutMS)
	defer cancel()

	var releasedStates []string
	var closedSessions []string

	if args.CloseAll {
		s.mu.Lock()
		proofList := make([]*managedProofSession, 0, len(s.proofSessions))
		for _, ps := range s.proofSessions {
			proofList = append(proofList, ps)
			closedSessions = append(closedSessions, ps.id)
			for h := range ps.handles {
				releasedStates = append(releasedStates, string(h))
				s.retiredStates[h] = struct{}{}
			}
		}
		clear(s.proofSessions)
		clear(s.proofByID)
		clear(s.stateToSession)

		editorList := make([]*managedEditorSession, 0, len(s.editorSessions))
		for _, ed := range s.editorSessions {
			editorList = append(editorList, ed)
			closedSessions = append(closedSessions, "editor:"+s.relPath(ed.path))
		}
		clear(s.editorSessions)

		checkerList := make([]*managedChecker, 0, len(s.checkers))
		for _, ck := range s.checkers {
			checkerList = append(checkerList, ck)
			closedSessions = append(closedSessions, "checker:"+ck.key)
		}
		clear(s.checkers)
		liveStates := len(s.stateToSession)
		liveSessions := s.liveSessionCountLocked()
		s.mu.Unlock()

		for _, ps := range proofList {
			ps.cancel()
			_ = ps.sess.Close()
		}
		for _, ed := range editorList {
			ed.cancel()
			_ = ed.sess.Close()
		}
		for _, ck := range checkerList {
			ck.cancel()
			_ = ck.checker.Close()
		}
		slices.Sort(releasedStates)
		slices.Sort(closedSessions)
		return s.packageToolResult(EvidenceTacticProvisional, map[string]any{
			"evidence_kind":   string(EvidenceTacticProvisional),
			"kernel_verified": false,
			"released_states": releasedStates,
			"closed_sessions": closedSessions,
			"live_states":     liveStates,
			"live_sessions":   liveSessions,
		}, false)
	}

	if args.EditorFile != "" {
		filePath, err := s.resolvePath(args.EditorFile, false, false)
		if err != nil {
			return s.toolError(EvidenceTacticProvisional, err)
		}
		s.mu.Lock()
		ed, ok := s.editorSessions[filePath]
		if ok {
			delete(s.editorSessions, filePath)
			closedSessions = append(closedSessions, "editor:"+s.relPath(filePath))
		}
		s.mu.Unlock()
		if ok {
			ed.cancel()
			_ = ed.sess.Close()
		}
	}

	// Group state handles by owning session.
	bySession := make(map[*managedProofSession][]proofstate.StateID)
	sessionsToClose := make(map[*managedProofSession]struct{})

	s.mu.Lock()
	if args.SessionID != "" {
		ms, ok := s.proofByID[args.SessionID]
		if !ok {
			s.mu.Unlock()
			return s.toolError(EvidenceTacticProvisional, fmt.Errorf("unknown session_id %q", args.SessionID))
		}
		sessionsToClose[ms] = struct{}{}
	}
	for _, id := range ids {
		ms, ok := s.stateToSession[id]
		if !ok {
			if _, retired := s.retiredStates[id]; retired {
				s.mu.Unlock()
				return s.toolError(EvidenceTacticProvisional, fmt.Errorf("state %q: %w", id, proofstate.ErrStaleState))
			}
			s.mu.Unlock()
			return s.toolError(EvidenceTacticProvisional, fmt.Errorf("state %q: %w", id, proofstate.ErrInvalidHandle))
		}
		bySession[ms] = append(bySession[ms], id)
		if args.CloseSession {
			sessionsToClose[ms] = struct{}{}
		}
	}

	// Detach sessions being closed and retire all their handles immediately.
	closingList := make([]*managedProofSession, 0, len(sessionsToClose))
	for ms := range sessionsToClose {
		delete(s.proofSessions, ms.key)
		delete(s.proofByID, ms.id)
		closedSessions = append(closedSessions, ms.id)
		for h := range ms.handles {
			delete(s.stateToSession, h)
			s.retiredStates[h] = struct{}{}
			releasedStates = append(releasedStates, string(h))
		}
		clear(ms.handles)
		delete(bySession, ms)
		closingList = append(closingList, ms)
	}

	// Detach individually released handles.
	for ms, list := range bySession {
		for _, h := range list {
			delete(ms.handles, h)
			delete(s.stateToSession, h)
			s.retiredStates[h] = struct{}{}
			releasedStates = append(releasedStates, string(h))
		}
	}
	s.mu.Unlock()

	for _, ms := range closingList {
		ms.cancel()
		_ = ms.sess.Close()
	}
	for ms, list := range bySession {
		if err := ms.sess.Release(callCtx, list...); err != nil {
			return s.toolError(EvidenceTacticProvisional, fmt.Errorf("release handles: %w", err))
		}
	}

	s.mu.Lock()
	liveStates := len(s.stateToSession)
	liveSessions := s.liveSessionCountLocked()
	s.mu.Unlock()

	slices.Sort(releasedStates)
	releasedStates = slices.Compact(releasedStates)
	slices.Sort(closedSessions)

	return s.packageToolResult(EvidenceTacticProvisional, map[string]any{
		"evidence_kind":   string(EvidenceTacticProvisional),
		"kernel_verified": false,
		"released_states": releasedStates,
		"closed_sessions": closedSessions,
		"live_states":     liveStates,
		"live_sessions":   liveSessions,
	}, false)
}

// 6. lean_search — cached leanindex.Capture + exp/search.Index ranking.
func (s *Server) toolLeanSearch(ctx context.Context, rawArgs json.RawMessage) CallToolResult {
	var args struct {
		Project         string   `json:"project"`
		Modules         []string `json:"modules"`
		GoalTarget      string   `json:"goal_target"`
		Hyps            []string `json:"hyps"`
		HeadConst       string   `json:"head_const"`
		RequireConsts   []string `json:"require_consts"`
		ExcludeNames    []string `json:"exclude_names"`
		ExcludeAxioms   []string `json:"exclude_axioms"`
		ImportedModules []string `json:"imported_modules"`
		Mode            string   `json:"mode"`
		Limit           int      `json:"limit"`
		TimeoutMS       int      `json:"timeout_ms"`
	}
	if err := decodeStrictJSON(rawArgs, &args); err != nil {
		return s.toolError(EvidenceIndex, err)
	}
	projDir, err := s.resolveProjectDir(args.Project)
	if err != nil {
		return s.toolError(EvidenceIndex, err)
	}

	mode := search.ModeStructural
	if args.Mode != "" {
		switch search.Mode(args.Mode) {
		case search.ModeStructural, search.ModeName:
			mode = search.Mode(args.Mode)
		default:
			return s.toolError(EvidenceIndex, fmt.Errorf("invalid search mode %q", args.Mode))
		}
	}
	limit := args.Limit
	if limit <= 0 {
		limit = 20
	}
	if limit > 200 {
		limit = 200
	}

	callCtx, cancel, _ := s.callContext(ctx, args.TimeoutMS)
	defer cancel()

	entry, cached, err := s.getSearchIndex(callCtx, projDir, args.Modules)
	if err != nil {
		return s.toolError(EvidenceIndex, err)
	}

	hits := entry.idx.Search(search.Query{
		GoalTarget:      args.GoalTarget,
		Hyps:            args.Hyps,
		HeadConst:       args.HeadConst,
		RequireConsts:   args.RequireConsts,
		ExcludeNames:    args.ExcludeNames,
		ExcludeAxioms:   args.ExcludeAxioms,
		ImportedModules: args.ImportedModules,
		Mode:            mode,
		Limit:           limit,
	})

	return s.packageToolResult(EvidenceIndex, map[string]any{
		"evidence_kind":   string(EvidenceIndex),
		"kernel_verified": false,
		"modules":         entry.modules,
		"build_sha256":    entry.buildSHA,
		"sources_sha256":  entry.sourcesSHA,
		"cached":          cached,
		"total_indexed":   len(entry.idx.Entries()),
		"returned":        len(hits),
		"hits":            hits,
	}, false)
}

type exportSummary struct {
	Module      string         `json:"module"`
	Name        string         `json:"name"`
	Kind        string         `json:"kind"`
	Universes   []string       `json:"universes"`
	BodyStatus  string         `json:"body_status"`
	ID          string         `json:"id"`
	StatementID string         `json:"statement_id"`
	BodyID      string         `json:"body_id,omitempty"`
	Statement   synthesis.Expr `json:"statement,omitempty"`
	Body        synthesis.Expr `json:"body,omitempty"`
}

type exportCollector struct {
	name        string
	namePrefix  string
	module      string
	kind        string
	includeExpr bool
	limit       int

	buf          bytes.Buffer
	provenance   synthesis.Provenance
	hasProv      bool
	totalMatched int
	truncated    bool
	records      []exportSummary
}

func (c *exportCollector) Write(p []byte) (int, error) {
	c.buf.Write(p)
	for {
		line, err := c.buf.ReadBytes('\n')
		if err != nil {
			// Put partial line back.
			c.buf.Write(line)
			break
		}
		trimmed := bytes.TrimSpace(line)
		if len(trimmed) == 0 {
			continue
		}
		var rec synthesis.Record
		if err := json.Unmarshal(trimmed, &rec); err != nil {
			return len(p), fmt.Errorf("decode exported record: %w", err)
		}
		if !c.hasProv {
			c.provenance = rec.Provenance
			c.hasProv = true
		}
		if c.name != "" && rec.Name != c.name {
			continue
		}
		if c.namePrefix != "" && !strings.HasPrefix(rec.Name, c.namePrefix) {
			continue
		}
		if c.module != "" && rec.Module != c.module {
			continue
		}
		if c.kind != "" && rec.Kind != c.kind {
			continue
		}
		c.totalMatched++
		if len(c.records) >= c.limit {
			c.truncated = true
			continue
		}
		item := exportSummary{
			Module:      rec.Module,
			Name:        rec.Name,
			Kind:        rec.Kind,
			Universes:   rec.Universes,
			BodyStatus:  rec.BodyStatus,
			ID:          rec.ID,
			StatementID: rec.StatementID,
			BodyID:      rec.BodyID,
		}
		if c.includeExpr {
			item.Statement = rec.Statement
			item.Body = rec.Body
		}
		c.records = append(c.records, item)
	}
	return len(p), nil
}

// 7. lean_export — bounded structured declaration export via exp/synthesis.Export.
func (s *Server) toolLeanExport(ctx context.Context, rawArgs json.RawMessage) CallToolResult {
	var args struct {
		Project     string   `json:"project"`
		Modules     []string `json:"modules"`
		TypesOnly   bool     `json:"types_only"`
		Internal    bool     `json:"internal"`
		Name        string   `json:"name"`
		NamePrefix  string   `json:"name_prefix"`
		Module      string   `json:"module"`
		Kind        string   `json:"kind"`
		IncludeExpr bool     `json:"include_expr"`
		Limit       int      `json:"limit"`
		TimeoutMS   int      `json:"timeout_ms"`
	}
	if err := decodeStrictJSON(rawArgs, &args); err != nil {
		return s.toolError(EvidenceIndex, err)
	}
	projDir, err := s.resolveProjectDir(args.Project)
	if err != nil {
		return s.toolError(EvidenceIndex, err)
	}

	limit := args.Limit
	if limit <= 0 {
		limit = 50
	}
	if limit > 500 {
		limit = 500
	}

	callCtx, cancel, _ := s.callContext(ctx, args.TimeoutMS)
	defer cancel()

	collector := &exportCollector{
		name:        args.Name,
		namePrefix:  args.NamePrefix,
		module:      args.Module,
		kind:        args.Kind,
		includeExpr: args.IncludeExpr,
		limit:       limit,
		records:     []exportSummary{},
	}
	err = synthesis.Export(callCtx, projDir, synthesis.Options{
		Modules:   args.Modules,
		TypesOnly: args.TypesOnly,
		Internal:  args.Internal,
	}, collector)
	if err != nil {
		return s.toolError(EvidenceIndex, fmt.Errorf("synthesis export: %w", err))
	}

	return s.packageToolResult(EvidenceIndex, map[string]any{
		"evidence_kind":   string(EvidenceIndex),
		"kernel_verified": false,
		"provenance":      collector.provenance,
		"total_matched":   collector.totalMatched,
		"returned":        len(collector.records),
		"truncated":       collector.truncated,
		"records":         collector.records,
	}, false)
}

// 8. lean_candidates — rank & trial on disposable forks, OR check synthesis.Candidate terms.
func (s *Server) toolLeanCandidates(ctx context.Context, rawArgs json.RawMessage) CallToolResult {
	var args struct {
		StateID             string                `json:"state_id"`
		Project             string                `json:"project"`
		Modules             []string              `json:"modules"`
		GoalTarget          string                `json:"goal_target"`
		Hyps                []string              `json:"hyps"`
		HeadConst           string                `json:"head_const"`
		RequireConsts       []string              `json:"require_consts"`
		ExcludeNames        []string              `json:"exclude_names"`
		ExcludeAxioms       []string              `json:"exclude_axioms"`
		Mode                string                `json:"mode"`
		Templates           []string              `json:"templates"`
		ExtraTactics        []string              `json:"extra_tactics"`
		MaxCandidates       int                   `json:"max_candidates"`
		TryAllCandidates    bool                  `json:"try_all_candidates"`
		KeepWinnerHandle    bool                  `json:"keep_winner_handle"`
		MaxHeartbeats       uint64                `json:"max_heartbeats"`
		Candidates          []synthesis.Candidate `json:"candidates"`
		AllowCompilerAxioms bool                  `json:"allow_compiler_axioms"`
		AllowCustomAxioms   []string              `json:"allow_custom_axioms"`
		TimeoutMS           int                   `json:"timeout_ms"`
	}
	if err := decodeStrictJSON(rawArgs, &args); err != nil {
		return s.toolError(EvidenceTacticProvisional, err)
	}

	callCtx, cancel, dur := s.callContext(ctx, args.TimeoutMS)
	defer cancel()

	policy := buildAxiomPolicy(args.AllowCompilerAxioms, args.AllowCustomAxioms)

	// Mode B: structured synthesis.Candidate terms checked via synthesis.Checker (loadExts := false).
	if len(args.Candidates) > 0 {
		if args.StateID != "" {
			return s.toolError(EvidenceKernelVerified, errors.New("specify either state_id or candidates, not both"))
		}
		projDir, err := s.resolveProjectDir(args.Project)
		if err != nil {
			return s.toolError(EvidenceKernelVerified, err)
		}
		mc, err := s.getOrOpenChecker(callCtx, projDir, args.Modules)
		if err != nil {
			return s.toolError(EvidenceKernelVerified, err)
		}
		results, prov, err := mc.checker.Check(callCtx, args.Candidates)
		if err != nil {
			s.dropChecker(mc.key, mc)
			return s.toolError(EvidenceKernelVerified, fmt.Errorf("synthesis check: %w", err))
		}

		allProved := len(results) > 0
		out := make([]map[string]any, len(results))
		for i, r := range results {
			violations := policy.Disallowed(r.Axioms)
			hasSorry := r.Status == "sorry" || slices.Contains(r.Axioms, "sorryAx")
			verified := r.Status == "proved" && !hasSorry && len(violations) == 0
			if !verified {
				allProved = false
			}
			item := map[string]any{
				"index":    i,
				"status":   r.Status,
				"axioms":   r.Axioms,
				"verified": verified,
			}
			if len(violations) > 0 {
				item["policy_violations"] = violations
			}
			out[i] = item
		}

		return s.packageToolResult(EvidenceKernelVerified, map[string]any{
			"evidence_kind":   string(EvidenceKernelVerified),
			"kernel_verified": allProved,
			"provenance":      prov,
			"results":         out,
		}, false)
	}

	// Mode A: rank via exp/search and trial on disposable proofstate forks.
	if args.StateID == "" {
		return s.toolError(EvidenceTacticProvisional, errors.New("state_id or candidates is required"))
	}
	sid := proofstate.StateID(args.StateID)
	ms, err := s.lookupStateSession(sid)
	if err != nil {
		return s.toolError(EvidenceTacticProvisional, err)
	}

	projDir := ms.dir
	if strings.TrimSpace(args.Project) != "" {
		projDir, err = s.resolveProjectDir(args.Project)
		if err != nil {
			return s.toolError(EvidenceTacticProvisional, err)
		}
	}
	mods := args.Modules
	if len(mods) == 0 {
		mods = ms.modules
	}

	st, err := ms.sess.Goals(callCtx, sid)
	if err != nil {
		return s.toolError(EvidenceTacticProvisional, fmt.Errorf("inspect state: %w", err))
	}

	goalTarget := strings.TrimSpace(args.GoalTarget)
	hyps := args.Hyps
	if goalTarget == "" && len(st.Goals) > 0 {
		goalTarget = st.Goals[0].Target
	}
	if len(hyps) == 0 && len(st.Goals) > 0 {
		for _, h := range st.Goals[0].Hyps {
			hyps = append(hyps, fmt.Sprintf("%s : %s", h.UserName, h.Type))
		}
	}

	mode := search.ModeStructural
	if args.Mode != "" {
		switch search.Mode(args.Mode) {
		case search.ModeStructural, search.ModeName:
			mode = search.Mode(args.Mode)
		default:
			return s.toolError(EvidenceTacticProvisional, fmt.Errorf("invalid search mode %q", args.Mode))
		}
	}
	maxCand := args.MaxCandidates
	if maxCand <= 0 {
		maxCand = 10
	}
	if maxCand > 50 {
		maxCand = 50
	}

	entry, _, err := s.getSearchIndex(callCtx, projDir, mods)
	if err != nil {
		return s.toolError(EvidenceTacticProvisional, err)
	}

	hits := entry.idx.Search(search.Query{
		GoalTarget:      goalTarget,
		Hyps:            hyps,
		HeadConst:       args.HeadConst,
		RequireConsts:   args.RequireConsts,
		ExcludeNames:    args.ExcludeNames,
		ExcludeAxioms:   args.ExcludeAxioms,
		ImportedModules: ms.modules,
		Mode:            mode,
		Limit:           maxCand,
	})

	templates := args.Templates
	if len(templates) == 0 {
		templates = search.DefaultTacticTemplates()
	}
	if err := callCtx.Err(); err != nil {
		return s.toolError(EvidenceTacticProvisional, err)
	}
	// Reserve worst-case transient handles: 1 fork + max(len(templates), len(extra_tactics)).
	batchSize := max(len(templates), len(args.ExtraTactics))
	transientReserve := 1 + batchSize
	s.mu.Lock()
	if err := s.reserveStatesLocked(transientReserve); err != nil {
		s.mu.Unlock()
		return s.toolError(EvidenceTacticProvisional, err)
	}
	s.mu.Unlock()

	effHB := s.capHeartbeats(args.MaxHeartbeats)
	stopVerifyCancel := context.AfterFunc(callCtx, ms.cancel)
	verifyRes, err := search.VerifyCandidates(ms.ctx, ms.sess, sid, hits, search.VerifyOptions{
		Templates:        templates,
		ExtraTactics:     args.ExtraTactics,
		MaxCandidates:    maxCand,
		TryAllCandidates: args.TryAllCandidates,
		KeepWinnerHandle: args.KeepWinnerHandle,
		Policy:           &policy,
		Budget: proofstate.Budget{
			MaxHeartbeats: effHB,
			Timeout:       dur,
		},
	})
	timedOut := !stopVerifyCancel()

	s.mu.Lock()
	s.pendingStates -= transientReserve
	if err == nil && !timedOut && !s.closed && args.KeepWinnerHandle && verifyRes.WinnerState != "" {
		ms.handles[verifyRes.WinnerState] = struct{}{}
		s.stateToSession[verifyRes.WinnerState] = ms
	}
	s.mu.Unlock()

	if timedOut {
		s.dropProofSession(ms)
		return s.toolError(EvidenceTacticProvisional, fmt.Errorf("verify candidates: %w", callCtx.Err()))
	}
	if err != nil {
		return s.toolError(EvidenceTacticProvisional, fmt.Errorf("verify candidates: %w", err))
	}

	kind := EvidenceTacticProvisional
	if verifyRes.Verified {
		kind = EvidenceKernelVerified
	}
	payload := map[string]any{
		"evidence_kind":   string(kind),
		"kernel_verified": verifyRes.Verified,
		"verified":        verifyRes.Verified,
		"ranked_hits":     hits,
		"outcomes":        verifyRes.Outcomes,
		"trace_summary": map[string]any{
			"schema":            verifyRes.Trace.Schema,
			"steps_attempted":   len(verifyRes.Trace.Steps),
			"final_script":      verifyRes.Trace.FinalScript,
			"score_verified":    verifyRes.Trace.ScoreVerified,
			"policy_violations": verifyRes.Trace.PolicyViolations,
			"notes":             verifyRes.Trace.Notes,
		},
	}
	if verifyRes.Winner != nil {
		payload["winner"] = verifyRes.Winner
	}
	if verifyRes.WinnerState != "" {
		payload["winner_state_id"] = string(verifyRes.WinnerState)
	}
	if verifyRes.BestProgress != nil {
		payload["best_progress"] = verifyRes.BestProgress
	}
	if verifyRes.Evidence != nil {
		payload["evidence"] = verifyRes.Evidence
	}
	return s.packageToolResult(kind, payload, false)
}

// 9. lean_challenge — bounded refutation and paired controls via exp/challenge.
func (s *Server) toolLeanChallenge(ctx context.Context, rawArgs json.RawMessage) CallToolResult {
	var args struct {
		Kind               string                      `json:"kind"`
		MaxSize            int                         `json:"max_size"`
		RequireSurjectiveG bool                        `json:"require_surjective_g"`
		Preset             string                      `json:"preset"`
		Pairs              [][2]uint32                 `json:"pairs"`
		System             string                      `json:"system"`
		CustomSystem       *challenge.PredictiveSystem `json:"custom_system"`
		S1                 int                         `json:"s1"`
		S2                 int                         `json:"s2"`
		Trace              []bool                      `json:"trace"`
		Tables             map[string][]int            `json:"tables"`
		LHSPath            []string                    `json:"lhs_path"`
		RHSPath            []string                    `json:"rhs_path"`
		MutateDecode0      bool                        `json:"mutate_decode0"`
		TimeoutMS          int                         `json:"timeout_ms"`
	}
	if err := decodeStrictJSON(rawArgs, &args); err != nil {
		return s.toolError(EvidenceChallenge, err)
	}
	if args.Kind == "" {
		return s.toolError(EvidenceChallenge, errors.New("kind is required"))
	}

	callCtx, cancel, _ := s.callContext(ctx, args.TimeoutMS)
	defer cancel()

	switch args.Kind {
	case "left_cancel":
		maxSize := args.MaxSize
		if maxSize <= 0 {
			maxSize = 3
		}
		if maxSize > 4 {
			return s.toolError(EvidenceChallenge, fmt.Errorf("max_size %d exceeds safety bound 4", maxSize))
		}
		res := challenge.SearchLeftCancel(callCtx, maxSize, args.RequireSurjectiveG)
		return s.packageToolResult(EvidenceChallenge, map[string]any{
			"evidence_kind":   string(EvidenceChallenge),
			"kernel_verified": false,
			"kind":            args.Kind,
			"status":          string(res.Status),
			"result":          res,
		}, false)

	case "guarded_bitvec":
		pairs := args.Pairs
		if len(pairs) == 0 {
			vals := []uint32{0, 1, 2, 7, 15, 255, 0x7fffffff, 0x80000000, 0xfffffffe, 0xffffffff}
			for _, a := range vals {
				for _, b := range vals {
					pairs = append(pairs, [2]uint32{a, b})
				}
			}
		}
		midpointNaive := func(a, b uint32) uint32 { return (a + b) / 2 }
		midpointExact := func(a, b uint32) uint32 { return uint32((uint64(a) + uint64(b)) / 2) }
		preset := args.Preset
		if preset == "" {
			preset = "midpoint_unguarded"
		}
		var guard func(uint32, uint32) bool
		switch preset {
		case "midpoint":
			guard = func(a, b uint32) bool { return a+b >= a }
		case "midpoint_unguarded":
			guard = nil
		case "vacuous_guard":
			guard = func(a, b uint32) bool { return a < b && b < a }
		default:
			return s.toolError(EvidenceChallenge, fmt.Errorf("unknown guarded_bitvec preset %q", preset))
		}
		res := challenge.CheckGuardedBitVecLaw(guard, midpointNaive, midpointExact, pairs)
		return s.packageToolResult(EvidenceChallenge, map[string]any{
			"evidence_kind":   string(EvidenceChallenge),
			"kernel_verified": false,
			"kind":            args.Kind,
			"preset":          preset,
			"status":          string(res.Status),
			"result":          res,
		}, false)

	case "predictive":
		var sys challenge.PredictiveSystem
		if args.CustomSystem != nil {
			sys = *args.CustomSystem
		} else {
			switch args.System {
			case "", "fork":
				sys = challenge.ForkSystem()
			case "hidden":
				sys = challenge.HiddenSystem()
			default:
				return s.toolError(EvidenceChallenge, fmt.Errorf("unknown predictive system %q", args.System))
			}
		}
		s1, s2 := args.S1, args.S2
		if args.CustomSystem == nil && s1 == 0 && s2 == 0 {
			s2 = 1
		}
		res := challenge.CheckPredictiveEquivalence(sys, s1, s2, args.Trace)
		return s.packageToolResult(EvidenceChallenge, map[string]any{
			"evidence_kind":   string(EvidenceChallenge),
			"kernel_verified": false,
			"kind":            args.Kind,
			"status":          string(res.Status),
			"result":          res,
		}, false)

	case "equality":
		tables := args.Tables
		if len(tables) == 0 {
			tables = challenge.BinaryDiagramTables()
		}
		if args.MutateDecode0 {
			if dec, ok := tables["decode"]; ok && len(dec) > 0 {
				decCopy := slices.Clone(dec)
				decCopy[0] = 12
				tables["decode"] = decCopy
			}
		}
		lhs := args.LHSPath
		if len(lhs) == 0 {
			lhs = []string{"support", "decode", "first"}
		}
		rhs := args.RHSPath
		if len(rhs) == 0 {
			rhs = []string{"root"}
		}
		res := challenge.CheckEqualityLaw(tables, lhs, rhs)
		return s.packageToolResult(EvidenceChallenge, map[string]any{
			"evidence_kind":   string(EvidenceChallenge),
			"kernel_verified": false,
			"kind":            args.Kind,
			"status":          string(res.Status),
			"result":          res,
		}, false)

	case "paired_controls":
		controls := challenge.RunPairedControls(callCtx)
		timeoutCheck := challenge.VerifyTimeoutInconclusive(callCtx)
		allPassed := timeoutCheck.Detected
		for _, c := range controls {
			if !c.Passed {
				allPassed = false
			}
		}
		return s.packageToolResult(EvidenceChallenge, map[string]any{
			"evidence_kind":        string(EvidenceChallenge),
			"kernel_verified":      false,
			"kind":                 args.Kind,
			"all_passed":           allPassed,
			"timeout_inconclusive": timeoutCheck,
			"controls":             controls,
		}, false)

	default:
		return s.toolError(EvidenceChallenge, fmt.Errorf("unknown challenge kind %q", args.Kind))
	}
}

// 10. lean_verify — independent kernel verification via VerifyReplay or prooftrace.Replay.
func (s *Server) toolLeanVerify(ctx context.Context, rawArgs json.RawMessage) CallToolResult {
	var args struct {
		StateID             string            `json:"state_id"`
		Project             string            `json:"project"`
		Modules             []string          `json:"modules"`
		Header              string            `json:"header"`
		Statement           string            `json:"statement"`
		Script              []string          `json:"script"`
		ExpectedStatementID string            `json:"expected_statement_id"`
		Options             map[string]string `json:"options"`
		AllowCompilerAxioms bool              `json:"allow_compiler_axioms"`
		AllowCustomAxioms   []string          `json:"allow_custom_axioms"`
		TimeoutMS           int               `json:"timeout_ms"`
	}
	if err := decodeStrictJSON(rawArgs, &args); err != nil {
		return s.toolError(EvidenceKernelVerified, err)
	}

	callCtx, cancel, dur := s.callContext(ctx, args.TimeoutMS)
	defer cancel()

	policy := buildAxiomPolicy(args.AllowCompilerAxioms, args.AllowCustomAxioms)

	// Mode A: verify completed proofstate handle.
	if args.StateID != "" {
		if strings.TrimSpace(args.Statement) != "" || len(args.Script) > 0 {
			return s.toolError(EvidenceKernelVerified, errors.New("specify either state_id or statement+script, not both"))
		}
		sid := proofstate.StateID(args.StateID)
		ms, err := s.lookupStateSession(sid)
		if err != nil {
			return s.toolError(EvidenceKernelVerified, err)
		}
		if err := callCtx.Err(); err != nil {
			return s.toolError(EvidenceKernelVerified, err)
		}
		stopVerifyCancel := context.AfterFunc(callCtx, ms.cancel)
		ev, err := ms.sess.VerifyReplay(ms.ctx, sid, policy)
		if !stopVerifyCancel() {
			s.dropProofSession(ms)
			return s.toolError(EvidenceKernelVerified, fmt.Errorf("verify replay: %w", callCtx.Err()))
		}
		if err != nil {
			if errors.Is(err, proofstate.ErrHasSorry) {
				return s.packageToolResult(EvidenceKernelVerified, map[string]any{
					"evidence_kind":   string(EvidenceKernelVerified),
					"kernel_verified": false,
					"verified":        false,
					"has_sorry":       true,
					"evidence":        ev,
					"error":           err.Error(),
				}, false)
			}
			return s.toolError(EvidenceKernelVerified, fmt.Errorf("verify replay: %w", err))
		}
		if args.ExpectedStatementID != "" && ev.StatementID != args.ExpectedStatementID {
			ev.Verified = false
			return s.packageToolResult(EvidenceKernelVerified, map[string]any{
				"evidence_kind":   string(EvidenceKernelVerified),
				"kernel_verified": false,
				"verified":        false,
				"evidence":        ev,
				"error":           fmt.Sprintf("statement identity mismatch: expected %s, got %s", args.ExpectedStatementID, ev.StatementID),
			}, false)
		}
		return s.packageToolResult(EvidenceKernelVerified, map[string]any{
			"evidence_kind":   string(EvidenceKernelVerified),
			"kernel_verified": ev.Verified,
			"verified":        ev.Verified,
			"evidence":        ev,
		}, false)
	}

	// Mode B: standalone script replay via prooftrace.Replay.
	if strings.TrimSpace(args.Statement) == "" || len(args.Script) == 0 {
		return s.toolError(EvidenceKernelVerified, errors.New("state_id or both statement and script are required"))
	}
	projDir, err := s.resolveProjectDir(args.Project)
	if err != nil {
		return s.toolError(EvidenceKernelVerified, err)
	}

	tr := prooftrace.Trace{
		Schema:              prooftrace.Schema,
		Header:              args.Header,
		Statement:           args.Statement,
		ExpectedStatementID: args.ExpectedStatementID,
		FinalScript:         args.Script,
	}
	openOpts := proofstate.OpenOptions{
		Modules:  args.Modules,
		Options:  args.Options,
		UseCache: s.cfg.UseCache,
		Budget: proofstate.Budget{
			MaxHeartbeats:  s.cfg.MaxHeartbeats,
			Timeout:        dur,
			MaxStates:      s.cfg.MaxStates,
			MaxOutputBytes: max(s.cfg.MaxOutputBytes*4, 4<<20),
		},
	}
	ev, err := prooftrace.Replay(callCtx, projDir, openOpts, tr, policy)
	if err != nil {
		// Distinguish verification rejection (sorry/policy/statement mismatch) from infra failure.
		if errors.Is(err, prooftrace.ErrHasSorry) ||
			errors.Is(err, prooftrace.ErrPolicyViolation) ||
			errors.Is(err, prooftrace.ErrStatementMismatch) ||
			errors.Is(err, prooftrace.ErrReplayUnverified) {
			return s.packageToolResult(EvidenceKernelVerified, map[string]any{
				"evidence_kind":   string(EvidenceKernelVerified),
				"kernel_verified": false,
				"verified":        false,
				"evidence":        ev,
				"error":           err.Error(),
			}, false)
		}
		return s.toolError(EvidenceKernelVerified, fmt.Errorf("replay script: %w", err))
	}

	return s.packageToolResult(EvidenceKernelVerified, map[string]any{
		"evidence_kind":   string(EvidenceKernelVerified),
		"kernel_verified": ev.Verified,
		"verified":        ev.Verified,
		"evidence":        ev,
	}, false)
}
