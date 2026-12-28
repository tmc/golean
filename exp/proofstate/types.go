package proofstate

import (
	"errors"
	"time"

	"github.com/tmc/golean/exp/synthesis"
	"github.com/tmc/golean/toolchain"
)

// Default resource bounds applied when Budget fields are zero.
const (
	// DefaultMaxHeartbeats matches Lean 4's default Core.Context.maxHeartbeats
	// (200,000 * 1,000 raw heartbeats as counted by IO.getNumHeartbeats).
	DefaultMaxHeartbeats uint64 = 200_000_000

	// DefaultMaxRecDepth matches a safe Lean 4 recursion depth limit.
	DefaultMaxRecDepth uint32 = 1024

	// DefaultTimeout bounds one worker request when no context deadline is set.
	DefaultTimeout = 30 * time.Second

	// DefaultMaxStates bounds the number of live saved state handles per session.
	DefaultMaxStates = 4096

	// DefaultMaxDepth bounds the depth of a tactic chain from a root goal.
	DefaultMaxDepth = 128

	// DefaultMaxOutputBytes bounds one JSON response line read from the worker.
	DefaultMaxOutputBytes = 16 << 20
)

// Sentinel errors returned by Session operations.
var (
	// ErrStaleState indicates a handle was released, superseded by Restart, or
	// invalidated when the worker stopped.
	ErrStaleState = errors.New("stale proof state handle")

	// ErrInputsChanged indicates project build artifacts or Lean sources changed
	// since the session was opened or restarted.
	ErrInputsChanged = errors.New("project inputs changed")

	// ErrSessionClosed indicates the session has been closed.
	ErrSessionClosed = errors.New("proofstate session is closed")

	// ErrBudgetExceeded indicates a handle, depth, output, or timeout budget was exceeded.
	ErrBudgetExceeded = errors.New("proofstate budget exceeded")

	// ErrInvalidHandle indicates an empty, malformed, or foreign StateID.
	ErrInvalidHandle = errors.New("invalid proof state handle")

	// ErrNotComplete indicates an operation requiring a closed proof was called
	// on a state with remaining open goals.
	ErrNotComplete = errors.New("proof state is not complete")

	// ErrHasSorry indicates the proof term contains or depends on sorryAx.
	ErrHasSorry = errors.New("proof contains sorry")
)

// StateID is an opaque, session-scoped handle to a saved Lean tactic state.
type StateID string

// Binding identifies the exact project environment and configuration to which
// a Session and all of its StateIDs are bound.
type Binding struct {
	Toolchain     toolchain.Identity `json:"toolchain"`
	BuildSHA256   string             `json:"buildSHA256"`
	SourcesSHA256 string             `json:"sourcesSHA256"`
	Modules       []string           `json:"modules"`
	Options       map[string]string  `json:"options,omitempty"`
	SourceVersion string             `json:"sourceVersion,omitempty"`
}

// Budget bounds resources for a session or an individual tactic attempt.
// Zero fields inherit from the session budget or package defaults.
type Budget struct {
	// MaxHeartbeats bounds Lean's raw heartbeat counter (IO.getNumHeartbeats,
	// matching Core.Context.maxHeartbeats). Zero uses the session default.
	MaxHeartbeats uint64 `json:"maxHeartbeats,omitempty"`

	// MaxRecDepth bounds Lean's Core.Context.maxRecDepth for an attempt.
	MaxRecDepth uint32 `json:"maxRecDepth,omitempty"`

	// Timeout bounds wall-clock execution of a single worker request.
	Timeout time.Duration `json:"timeout,omitempty"`

	// MaxStates caps the number of live StateIDs held by the session.
	MaxStates int `json:"maxStates,omitempty"`

	// MaxDepth caps the tactic chain depth from a root goal.
	MaxDepth int `json:"maxDepth,omitempty"`

	// MaxOutputBytes caps the size of a single JSON response line from the worker.
	MaxOutputBytes int `json:"maxOutputBytes,omitempty"`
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

// OpenOptions configures a proofstate Session.
type OpenOptions struct {
	// Modules lists Lean modules to import. When empty, all locally built
	// modules discovered by batchinspect.Snapshot are imported.
	Modules []string

	// Budget sets session-wide defaults for tactic execution and handle limits.
	Budget Budget

	// Options sets Lean options (bool, nat, or string values) applied during
	// environment import and tactic elaboration.
	Options map[string]string

	// SourceVersion is an optional caller-supplied tag recorded in Binding.
	SourceVersion string

	// UseCache compiles and caches the worker binary per toolchain revision
	// for faster cold startup, falling back to `lean --run` on failure.
	UseCache bool

	// Toolchain optionally supplies a pre-verified Lean toolchain instead of
	// reading lean-toolchain via toolchain.Subprocess.
	Toolchain *toolchain.Toolchain
}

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

// Diagnostic is a Lean message captured during goal creation or a tactic step.
type Diagnostic struct {
	Severity string `json:"severity"`
	Message  string `json:"message"`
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
// both a fresh Lean process replay and an independent synthesis.Checker
// kernel check under an axioms.AxiomPolicy.
type ReplayEvidence struct {
	Verified         bool                 `json:"verified"`
	FreshProcessOK   bool                 `json:"freshProcessOK"`
	KernelStatus     string               `json:"kernelStatus"`
	StatementID      string               `json:"statementID,omitempty"`
	BodyID           string               `json:"bodyID,omitempty"`
	Axioms           []string             `json:"axioms"`
	PolicyViolations []string             `json:"policyViolations,omitempty"`
	Script           string               `json:"script"`
	Provenance       synthesis.Provenance `json:"provenance"`
	Elapsed          time.Duration        `json:"elapsed"`
}
