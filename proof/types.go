package proof

import (
	"time"

	"github.com/tmc/golean/expr"
	"github.com/tmc/golean/internal/proofworker"
	"github.com/tmc/golean/toolchain"
)

// Default resource bounds applied when Budget fields are zero.
const (
	DefaultMaxHeartbeats  uint64 = 200_000_000
	DefaultMaxRecDepth    uint32 = 1024
	DefaultTimeout               = 30 * time.Second
	DefaultMaxStates             = 4096
	DefaultMaxDepth              = 128
	DefaultMaxOutputBytes        = 16 << 20
)

// Budget bounds resources for a session or an individual tactic attempt.
// Zero fields inherit from the session budget or package defaults.
type Budget struct {
	MaxHeartbeats  uint64        `json:"maxHeartbeats,omitempty"`
	MaxRecDepth    uint32        `json:"maxRecDepth,omitempty"`
	Timeout        time.Duration `json:"timeout,omitempty"`
	MaxStates      int           `json:"maxStates,omitempty"`
	MaxDepth       int           `json:"maxDepth,omitempty"`
	MaxOutputBytes int           `json:"maxOutputBytes,omitempty"`
}

// DefaultBudget returns a Budget populated with safe package defaults.
func DefaultBudget() Budget {
	return Budget{
		MaxHeartbeats:  DefaultMaxHeartbeats,
		MaxRecDepth:    DefaultMaxRecDepth,
		Timeout:        DefaultTimeout,
		MaxStates:      DefaultMaxStates,
		MaxDepth:       DefaultMaxDepth,
		MaxOutputBytes: DefaultMaxOutputBytes,
	}
}

func mergeBudget(base, override Budget) Budget {
	out := base
	if override.MaxHeartbeats > 0 {
		out.MaxHeartbeats = override.MaxHeartbeats
	}
	if override.MaxRecDepth > 0 {
		out.MaxRecDepth = override.MaxRecDepth
	}
	if override.Timeout > 0 {
		out.Timeout = override.Timeout
	}
	if override.MaxStates > 0 {
		out.MaxStates = override.MaxStates
	}
	if override.MaxDepth > 0 {
		out.MaxDepth = override.MaxDepth
	}
	if override.MaxOutputBytes > 0 {
		out.MaxOutputBytes = override.MaxOutputBytes
	}
	return out
}

// Diagnostic is a Lean diagnostic message captured during parsing,
// elaboration, or tactic execution.
type Diagnostic = proofworker.Diagnostic

// Mode selects Lean kernel vs Meta-level evaluation.
type Mode int

const (
	// ModeKernel runs Lean's kernel checker/reducer/defeq (strict kernel
	// transparency, ignoring @[irreducible] / @[reducible] Meta attributes).
	ModeKernel Mode = iota

	// ModeMeta runs Lean's MetaM inference/whnf/isDefEq under [Reducibility].
	ModeMeta
)

// Reducibility selects Meta-level unfolding transparency when Mode == ModeMeta.
// Ignored when Mode == ModeKernel.
type Reducibility int

const (
	ReducibleDefault Reducibility = iota
	ReducibleOnly                 // @[reducible] only
	ReducibleAll                  // all non-opaque definitions
	ReducibleOpaque               // no definition unfolding
)

// EvalOptions controls kernel vs Meta evaluation on [Env] expression operations.
type EvalOptions struct {
	Mode         Mode
	Reducibility Reducibility
}

// Binding identifies the exact project environment and configuration to which
// a Session and all of its handles are bound.
type Binding struct {
	Toolchain     toolchain.Identity `json:"toolchain"`
	BuildSHA256   string             `json:"buildSHA256"`
	SourcesSHA256 string             `json:"sourcesSHA256"`
	Modules       []string           `json:"modules"`
	Options       map[string]string  `json:"options,omitempty"`
	SourceVersion string             `json:"sourceVersion,omitempty"`
}

// Provenance identifies the toolchain, module, and input digests observed when
// checking a proof or declaration.
type Provenance struct {
	Toolchain     toolchain.Identity `json:"toolchain"`
	BuildSHA256   string             `json:"buildSHA256"`
	SourcesSHA256 string             `json:"sourcesSHA256"`
	InputsDigest  string             `json:"inputsDigest"`
	Module        string             `json:"module,omitempty"`
	Modules       []string           `json:"modules,omitempty"`
	WorkerSHA256  string             `json:"workerSHA256,omitempty"`
}

// OpenOptions configures a [Session].
type OpenOptions struct {
	Modules       []string
	Budget        Budget
	Options       map[string]string
	SourceVersion string
	UseCache      bool
	Toolchain     *toolchain.Toolchain
}

// ElaboratedProp represents a type-checked proposition elaborated in a
// specific [*Session] and [*Env] branch. Passing it to another session, a
// closed session, or a released/different *Env returns ErrStaleHandle or
// ErrSessionClosed.
type ElaboratedProp struct {
	StatementID string       `json:"statementID"`
	ExactID     string       `json:"exactID"`
	Type        expr.Expr    `json:"-"`
	LevelParams []expr.Name  `json:"levelParams,omitempty"`
	PrettyType  string       `json:"prettyType,omitempty"`
	Diagnostics []Diagnostic `json:"diagnostics,omitempty"`

	session *Session
	env     *Env
	gen     uint64
}

// ProofResult reports the outcome of [Env.CheckProof].
type ProofResult struct {
	Proved           bool         `json:"proved"`
	StatementID      string       `json:"statementID"`
	BodyID           string       `json:"bodyID,omitempty"`
	Diagnostics      []Diagnostic `json:"diagnostics,omitempty"`
	Dependencies     []string     `json:"dependencies,omitempty"`
	Axioms           []string     `json:"axioms"`
	PolicyViolations []string     `json:"policyViolations,omitempty"`
	Provenance       Provenance   `json:"provenance"`
}

// DeclInfo summarizes a Lean declaration checked, added, or looked up in an [*Env].
type DeclInfo struct {
	Name         expr.Name    `json:"name"`
	Kind         string       `json:"kind"`
	Module       string       `json:"module,omitempty"`
	Universes    []expr.Name  `json:"universes,omitempty"`
	Type         expr.Expr    `json:"-"`
	PrettyType   string       `json:"prettyType,omitempty"`
	HasValue     bool         `json:"hasValue,omitempty"`
	Value        expr.Expr    `json:"-"`
	StatementID  string       `json:"statementID,omitempty"`
	BodyID       string       `json:"bodyID,omitempty"`
	Axioms       []string     `json:"axioms"`
	Dependencies []string     `json:"dependencies,omitempty"`
	Unsafe       bool         `json:"unsafe,omitempty"`
	Diagnostics  []Diagnostic `json:"diagnostics,omitempty"`
	Provenance   Provenance   `json:"provenance"`
}

// StateID is an opaque, session-scoped handle to a saved Lean tactic state.
type StateID string

// Hypothesis describes one local declaration in a goal's local context.
type Hypothesis struct {
	FVarID   string  `json:"fvarId"`
	UserName string  `json:"userName"`
	Type     string  `json:"type"`
	Value    *string `json:"value,omitempty"`
	IsLet    bool    `json:"isLet,omitempty"`
}

// Goal describes one open metavariable goal in a proof state.
type Goal struct {
	MVarID string       `json:"mvarId"`
	Tag    string       `json:"tag,omitempty"`
	Target string       `json:"target"`
	Hyps   []Hypothesis `json:"hyps"`
	MVars  []string     `json:"mvars,omitempty"`
}

// State is a structured snapshot of a saved Lean tactic proof state.
type State struct {
	ID       StateID `json:"id"`
	Parent   StateID `json:"parent,omitempty"`
	Depth    int     `json:"depth"`
	Binding  Binding `json:"binding"`
	Goals    []Goal  `json:"goals"`
	Complete bool    `json:"complete"`
	HasSorry bool    `json:"hasSorry"`
}

// StepResult describes the outcome of applying one tactic to a saved state.
type StepResult struct {
	OK             bool          `json:"ok"`
	State          *State        `json:"state,omitempty"`
	Tactic         string        `json:"tactic"`
	Progress       bool          `json:"progress"`
	Diagnostics    []Diagnostic  `json:"diagnostics,omitempty"`
	Heartbeats     uint64        `json:"heartbeats"`
	Elapsed        time.Duration `json:"elapsed"`
	BudgetExceeded bool          `json:"budgetExceeded,omitempty"`
	Error          string        `json:"error,omitempty"`
}

// ReplayEvidence records independent verification of a completed proof via
// fresh Lean process script replay, independent kernel checking (loadExts := false),
// statement identity checking, and AxiomPolicy enforcement.
type ReplayEvidence struct {
	Verified         bool          `json:"verified"`
	FreshProcessOK   bool          `json:"freshProcessOK"`
	KernelChecked    bool          `json:"kernelChecked"`
	KernelStatus     string        `json:"kernelStatus"`
	StatementID      string        `json:"statementID,omitempty"`
	BodyID           string        `json:"bodyID,omitempty"`
	Axioms           []string      `json:"axioms"`
	PolicyViolations []string      `json:"policyViolations,omitempty"`
	Script           string        `json:"script"`
	Provenance       Provenance    `json:"provenance"`
	Elapsed          time.Duration `json:"elapsed"`
}

// LemmaQuery specifies verified lemma retrieval criteria against an [*Env].
type LemmaQuery struct {
	GoalTarget    string       `json:"goalTarget,omitempty"`
	GoalExpr      expr.Expr    `json:"-"`
	LevelParams   []expr.Name  `json:"levelParams,omitempty"`
	Hyps          []string     `json:"hyps,omitempty"`
	HeadConst     string       `json:"headConst,omitempty"`
	RequireConsts []string     `json:"requireConsts,omitempty"`
	ExcludeNames  []string     `json:"excludeNames,omitempty"`
	Policy        *AxiomPolicy `json:"policy,omitempty"`
	IncludeDefs   bool         `json:"includeDefs,omitempty"`
	Limit         int          `json:"limit,omitempty"`
}

// LemmaHit is one policy-verified declaration returned by [Env.FindLemmas].
type LemmaHit struct {
	Name       expr.Name `json:"name"`
	Module     string    `json:"module"`
	Kind       string    `json:"kind"`
	PrettyType string    `json:"prettyType"`
	Type       expr.Expr `json:"-"`
	Axioms     []string  `json:"axioms"`
	Score      float64   `json:"score"`
	Matched    []string  `json:"matched,omitempty"`
}
