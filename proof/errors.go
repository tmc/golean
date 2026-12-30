package proof

import "errors"

// Request rejection errors. On these errors the Session and parent *Env /
// StateID handles remain valid and reusable.
var (
	// ErrRejected indicates a request was rejected due to parse, elaboration,
	// type-checking, validation, or tactic failure.
	ErrRejected = errors.New("proof request rejected")

	// ErrNotDefEq indicates two expressions or types are not definitionally equal.
	ErrNotDefEq = errors.New("expressions are not definitionally equal")

	// ErrNotComplete indicates an operation requiring a closed proof was called
	// on a proof or tactic state with remaining open goals.
	ErrNotComplete = errors.New("proof state is not complete")

	// ErrHasSorry indicates a proof or declaration depends on sorryAx.
	ErrHasSorry = errors.New("proof contains sorry")

	// ErrPolicyViolation indicates a proof or declaration relies on axioms
	// disallowed by the caller's AxiomPolicy.
	ErrPolicyViolation = errors.New("axiom policy violated")

	// ErrBudgetExceeded indicates a heartbeat, recursion depth, handle, tactic
	// depth, output byte, or timeout budget was exceeded.
	ErrBudgetExceeded = errors.New("proof budget exceeded")
)

// Infrastructure and invalidation errors.
var (
	// ErrSessionClosed indicates the Session has been closed.
	ErrSessionClosed = errors.New("proof session is closed")

	// ErrStaleHandle indicates an *Env, *ElaboratedProp, or StateID handle was
	// released, invalidated by Restart, belongs to another Session, or is invalid.
	ErrStaleHandle = errors.New("stale proof handle")

	// ErrInputsChanged indicates project build artifacts or Lean sources changed
	// since the Session was opened or restarted.
	ErrInputsChanged = errors.New("project inputs changed")

	// ErrStaleBuild indicates a tracked .lean source file is newer than its
	// built .olean artifact or a requested local module has no built .olean.
	ErrStaleBuild = errors.New("stale or missing Lean build artifacts")
)
