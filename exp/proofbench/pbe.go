package proofbench

import (
	"context"
	"errors"
	"fmt"
	"maps"
	"slices"
	"strings"
	"time"

	"github.com/tmc/golean/exp/challenge"
	"github.com/tmc/golean/exp/internal/axioms"
	"github.com/tmc/golean/exp/proofstate"
	"github.com/tmc/golean/exp/synthesis"
)

// CheckOutcome status values returned by [Verifier] implementations.
const (
	// CheckStatusProved indicates full independent Lean kernel verification
	// with zero sorryAx, permitted axioms, and matching statement identity.
	CheckStatusProved = "proved"

	// CheckStatusRefuted indicates a concrete counterexample or countermodel
	// witness falsified the candidate claim.
	CheckStatusRefuted = "refuted"

	// CheckStatusRejectedSorry indicates the candidate proof depended on sorry or sorryAx.
	CheckStatusRejectedSorry = "rejected_sorry"

	// CheckStatusRejectedPolicy indicates the candidate proof used axioms
	// disallowed by the configured axioms.AxiomPolicy.
	CheckStatusRejectedPolicy = "rejected_policy"

	// CheckStatusRejectedProof indicates the supplied tactic script or kernel
	// term failed to prove the statement (without proving the statement false).
	CheckStatusRejectedProof = "rejected_proof"

	// CheckStatusStatementMismatch indicates the verified kernel statement ID
	// did not match Candidate.ExpectedStatementID.
	CheckStatusStatementMismatch = "statement_mismatch"

	// CheckStatusInconclusive indicates a timeout, cancellation, missing input,
	// or verifier error prevented reaching a verdict.
	CheckStatusInconclusive = "inconclusive"
)

// Candidate describes one PBE or synthesis proof candidate handed to a
// GoLean [Verifier] without importing external PBE packages.
type Candidate struct {
	ID                  string               `json:"id"`
	Name                string               `json:"name"`
	Header              string               `json:"header,omitempty"`
	Statement           string               `json:"statement"`
	TacticScript        string               `json:"tacticScript,omitempty"`
	ExpectedStatementID string               `json:"expectedStatementID,omitempty"`
	Expr                *synthesis.Candidate `json:"expr,omitempty"`
	GrammarVersion      string               `json:"grammarVersion,omitempty"`
	Metadata            map[string]string    `json:"metadata,omitempty"`
}

// Witness records concrete evidence for a refutation or distinguishing check.
type Witness struct {
	Kind     string            `json:"kind"`
	Domain   string            `json:"domain,omitempty"`
	Inputs   map[string]string `json:"inputs,omitempty"`
	LHS      string            `json:"lhs,omitempty"`
	RHS      string            `json:"rhs,omitempty"`
	Expected string            `json:"expected,omitempty"`
	Observed string            `json:"observed,omitempty"`
	Detail   string            `json:"detail,omitempty"`
}

// CheckOutcome reports the verification verdict, axiom audit, witness, and
// kernel provenance for a [Candidate].
type CheckOutcome struct {
	Status           string                      `json:"status"`
	Verified         bool                        `json:"verified"`
	Axioms           []string                    `json:"axioms,omitempty"`
	PolicyViolations []string                    `json:"policyViolations,omitempty"`
	HasSorry         bool                        `json:"hasSorry,omitempty"`
	ToolVersion      string                      `json:"toolVersion,omitempty"`
	StatementID      string                      `json:"statementID,omitempty"`
	BodyID           string                      `json:"bodyID,omitempty"`
	Diagnostics      string                      `json:"diagnostics,omitempty"`
	Witness          *Witness                    `json:"witness,omitempty"`
	NonVacuity       *challenge.NonVacuityReport `json:"nonVacuity,omitempty"`
	Provenance       *synthesis.Provenance       `json:"provenance,omitempty"`
	Elapsed          time.Duration               `json:"elapsed"`
}

// Verifier independently checks a [Candidate] and returns a structured
// [CheckOutcome]. Implementations must never treat a finite pass as a proof,
// and must return CheckStatusInconclusive on timeout or evaluator error.
type Verifier interface {
	Verify(ctx context.Context, c Candidate) (CheckOutcome, error)
}

// VerifierFunc adapts a function into a [Verifier].
type VerifierFunc func(ctx context.Context, c Candidate) (CheckOutcome, error)

// Verify calls f(ctx, c).
func (f VerifierFunc) Verify(ctx context.Context, c Candidate) (CheckOutcome, error) {
	return f(ctx, c)
}

// PreCheckFunc runs an optional bounded refutation or non-vacuity check before
// invoking Lean. A finite pass from PreCheckFunc is NEVER treated as proof;
// only a concrete refutation short-circuits verification.
type PreCheckFunc func(ctx context.Context, c Candidate) (*challenge.Result, error)

// KernelVerifier implements [Verifier] using GoLean's independent verification
// pipeline: optional [exp/challenge] pre-check refutation, [proofstate.VerifyScript]
// (fresh Lean process replay + independent [synthesis.Checker] with
// loadExts := false), and [axioms.AxiomPolicy] enforcement.
type KernelVerifier struct {
	Dir         string
	OpenOptions proofstate.OpenOptions
	Policy      axioms.AxiomPolicy
	PreCheck    PreCheckFunc
}

// NewKernelVerifier returns a [KernelVerifier] configured with
// [axioms.CoreAxiomPolicy] and cached worker startup for dir and modules.
func NewKernelVerifier(dir string, modules []string) *KernelVerifier {
	return &KernelVerifier{
		Dir: dir,
		OpenOptions: proofstate.OpenOptions{
			Modules:  slices.Clone(modules),
			UseCache: true,
		},
		Policy: axioms.CoreAxiomPolicy(),
	}
}

// Verify checks candidate c against the optional PreCheck oracle and the Lean
// kernel. It explicitly rejects sorry, disallowed axioms, and statement ID
// mismatches, and returns CheckStatusInconclusive on timeout or error.
func (v *KernelVerifier) Verify(ctx context.Context, c Candidate) (CheckOutcome, error) {
	start := time.Now()
	if v == nil {
		return CheckOutcome{
			Status:      CheckStatusInconclusive,
			Diagnostics: "nil kernel verifier",
			Elapsed:     time.Since(start),
		}, fmt.Errorf("verify candidate %q: nil kernel verifier", c.ID)
	}
	if ctx == nil {
		ctx = context.Background()
	}
	if err := ctx.Err(); err != nil {
		return CheckOutcome{
			Status:      CheckStatusInconclusive,
			Diagnostics: err.Error(),
			Elapsed:     time.Since(start),
		}, err
	}

	var nonVac *challenge.NonVacuityReport
	if v.PreCheck != nil {
		res, err := v.PreCheck(ctx, c)
		if err != nil {
			return CheckOutcome{
				Status:      CheckStatusInconclusive,
				Diagnostics: err.Error(),
				Elapsed:     time.Since(start),
			}, fmt.Errorf("pre-check candidate %q: %w", c.ID, err)
		}
		if res != nil {
			nonVac = res.NonVacuity
			switch res.Status {
			case challenge.StatusRefuted:
				return CheckOutcome{
					Status:      CheckStatusRefuted,
					Verified:    false,
					Witness:     witnessFromChallenge(res.Witness),
					NonVacuity:  res.NonVacuity,
					Diagnostics: witnessDetail(res),
					Elapsed:     time.Since(start),
				}, nil
			case challenge.StatusInconclusive, challenge.StatusError:
				diag := res.Diagnostics
				if diag == "" {
					diag = fmt.Sprintf("pre-check returned %s", res.Status)
				}
				return CheckOutcome{
					Status:      CheckStatusInconclusive,
					Verified:    false,
					NonVacuity:  res.NonVacuity,
					Diagnostics: diag,
					Elapsed:     time.Since(start),
				}, fmt.Errorf("pre-check candidate %q inconclusive: %s", c.ID, diag)
			case challenge.StatusPassed:
				// Finite pass is never proof; proceed to independent kernel verification.
			}
		}
	}

	if err := ctx.Err(); err != nil {
		return CheckOutcome{
			Status:      CheckStatusInconclusive,
			NonVacuity:  nonVac,
			Diagnostics: err.Error(),
			Elapsed:     time.Since(start),
		}, err
	}

	if c.Expr != nil {
		return v.verifyExpr(ctx, c, nonVac, start)
	}
	return v.verifyScript(ctx, c, nonVac, start)
}

func (v *KernelVerifier) verifyExpr(ctx context.Context, c Candidate, nonVac *challenge.NonVacuityReport, start time.Time) (CheckOutcome, error) {
	stmtID, err := c.Expr.Statement.ID(c.Expr.Parameters)
	if err != nil {
		return CheckOutcome{
			Status:      CheckStatusInconclusive,
			NonVacuity:  nonVac,
			Diagnostics: err.Error(),
			Elapsed:     time.Since(start),
		}, fmt.Errorf("validate candidate %q statement expr: %w", c.ID, err)
	}
	var bodyID string
	if len(c.Expr.Proof) > 0 {
		bodyID, err = c.Expr.Proof.ID(c.Expr.Parameters)
		if err != nil {
			return CheckOutcome{
				Status:      CheckStatusInconclusive,
				StatementID: stmtID,
				NonVacuity:  nonVac,
				Diagnostics: err.Error(),
				Elapsed:     time.Since(start),
			}, fmt.Errorf("validate candidate %q proof expr: %w", c.ID, err)
		}
	}

	results, prov, err := synthesis.Check(ctx, v.Dir, v.OpenOptions.Modules, []synthesis.Candidate{*c.Expr})
	if err != nil {
		return CheckOutcome{
			Status:      CheckStatusInconclusive,
			StatementID: stmtID,
			BodyID:      bodyID,
			NonVacuity:  nonVac,
			Diagnostics: err.Error(),
			Elapsed:     time.Since(start),
		}, fmt.Errorf("kernel check candidate %q: %w", c.ID, err)
	}
	if len(results) != 1 {
		return CheckOutcome{
			Status:      CheckStatusInconclusive,
			StatementID: stmtID,
			BodyID:      bodyID,
			NonVacuity:  nonVac,
			Diagnostics: fmt.Sprintf("expected 1 kernel result, got %d", len(results)),
			Elapsed:     time.Since(start),
		}, fmt.Errorf("kernel check candidate %q: unexpected result count %d", c.ID, len(results))
	}

	res := results[0]
	provCopy := prov
	out := CheckOutcome{
		Axioms:      slices.Clone(res.Axioms),
		ToolVersion: prov.Toolchain.Release,
		StatementID: stmtID,
		BodyID:      bodyID,
		NonVacuity:  nonVac,
		Provenance:  &provCopy,
		Elapsed:     time.Since(start),
	}

	if res.Status == "sorry" || slices.Contains(res.Axioms, "sorryAx") {
		out.Status = CheckStatusRejectedSorry
		out.HasSorry = true
		out.Diagnostics = "kernel rejected proof containing sorryAx"
		return out, nil
	}
	if bad := v.Policy.Disallowed(res.Axioms); len(bad) > 0 {
		out.Status = CheckStatusRejectedPolicy
		out.PolicyViolations = bad
		out.Diagnostics = fmt.Sprintf("disallowed axioms: %s", strings.Join(bad, ", "))
		return out, nil
	}
	if c.ExpectedStatementID != "" && stmtID != c.ExpectedStatementID {
		out.Status = CheckStatusStatementMismatch
		out.Diagnostics = fmt.Sprintf("statement ID mismatch: expected %s, got %s", c.ExpectedStatementID, stmtID)
		return out, nil
	}
	if res.Status != "proved" {
		out.Status = CheckStatusRejectedProof
		out.Diagnostics = fmt.Sprintf("kernel rejected candidate with status %q", res.Status)
		return out, nil
	}
	out.Status = CheckStatusProved
	out.Verified = true
	return out, nil
}

func (v *KernelVerifier) verifyScript(ctx context.Context, c Candidate, nonVac *challenge.NonVacuityReport, start time.Time) (CheckOutcome, error) {
	stmt := strings.TrimSpace(c.Statement)
	script := strings.TrimSpace(c.TacticScript)
	if stmt == "" || script == "" {
		return CheckOutcome{
			Status:      CheckStatusInconclusive,
			NonVacuity:  nonVac,
			Diagnostics: "candidate requires non-empty statement and tacticScript",
			Elapsed:     time.Since(start),
		}, fmt.Errorf("verify candidate %q: missing statement or tacticScript", c.ID)
	}

	ev, err := proofstate.VerifyScript(ctx, v.Dir, v.OpenOptions, c.Header, stmt, []string{script}, v.Policy)
	out := CheckOutcome{
		Axioms:           slices.Clone(ev.Axioms),
		PolicyViolations: slices.Clone(ev.PolicyViolations),
		ToolVersion:      ev.Provenance.Toolchain.Release,
		StatementID:      ev.StatementID,
		BodyID:           ev.BodyID,
		NonVacuity:       nonVac,
		Elapsed:          time.Since(start),
	}
	if ev.Provenance.Toolchain.Release != "" || ev.Provenance.Build != "" {
		provCopy := ev.Provenance
		out.Provenance = &provCopy
	}

	if err != nil {
		if errors.Is(err, proofstate.ErrHasSorry) {
			out.Status = CheckStatusRejectedSorry
			out.HasSorry = true
			out.Diagnostics = err.Error()
			return out, nil
		}
		if ctx.Err() != nil || errors.Is(err, context.DeadlineExceeded) || errors.Is(err, context.Canceled) || errors.Is(err, proofstate.ErrBudgetExceeded) {
			out.Status = CheckStatusInconclusive
			out.Diagnostics = err.Error()
			return out, err
		}
		if errors.Is(err, proofstate.ErrNotComplete) || strings.Contains(err.Error(), "replay step") || strings.Contains(err.Error(), "start goal") {
			out.Status = CheckStatusRejectedProof
			out.Diagnostics = err.Error()
			return out, nil
		}
		out.Status = CheckStatusInconclusive
		out.Diagnostics = err.Error()
		return out, err
	}

	if ev.KernelStatus == "sorry" || slices.Contains(ev.Axioms, "sorryAx") {
		out.Status = CheckStatusRejectedSorry
		out.HasSorry = true
		out.Diagnostics = "proof depends on sorryAx"
		return out, nil
	}
	if len(ev.PolicyViolations) > 0 {
		out.Status = CheckStatusRejectedPolicy
		out.Diagnostics = fmt.Sprintf("disallowed axioms: %s", strings.Join(ev.PolicyViolations, ", "))
		return out, nil
	}
	if c.ExpectedStatementID != "" && ev.StatementID != c.ExpectedStatementID {
		out.Status = CheckStatusStatementMismatch
		out.Diagnostics = fmt.Sprintf("statement ID mismatch: expected %s, got %s", c.ExpectedStatementID, ev.StatementID)
		return out, nil
	}
	if !ev.Verified || !ev.FreshProcessOK || ev.KernelStatus != "proved" {
		out.Status = CheckStatusRejectedProof
		out.Diagnostics = fmt.Sprintf("independent verification failed (fresh=%t kernel=%q)", ev.FreshProcessOK, ev.KernelStatus)
		return out, nil
	}

	out.Status = CheckStatusProved
	out.Verified = true
	return out, nil
}

// CheckBitVec32MidpointOverbroad checks the overbroad uint32 midpoint rewrite
// (a + b) / 2 == exact_midpoint(a, b) using [challenge.CheckGuardedBitVecLaw],
// refuting it at the concrete overflow pair (0x80000000, 0x80000000).
func CheckBitVec32MidpointOverbroad(guarded bool) challenge.Result {
	pairs := [][2]uint32{
		{0, 0},
		{2, 6},
		{10, 20},
		{0x7fffffff, 0x7fffffff},
		{0x80000000, 0x80000000},
		{0xffffffff, 0xffffffff},
	}
	naive := func(a, b uint32) uint32 { return (a + b) / 2 }
	exact := func(a, b uint32) uint32 { return uint32((uint64(a) + uint64(b)) / 2) }
	var guard func(uint32, uint32) bool
	if guarded {
		guard = func(a, b uint32) bool { return uint64(a)+uint64(b) < (1 << 32) }
	}
	return challenge.CheckGuardedBitVecLaw(guard, naive, exact, pairs)
}

func witnessFromChallenge(w *challenge.Witness) *Witness {
	if w == nil {
		return nil
	}
	out := &Witness{
		Kind:     w.Kind,
		Domain:   w.Domain,
		Inputs:   maps.Clone(w.Inputs),
		LHS:      w.Observed,
		RHS:      w.Expected,
		Expected: w.Expected,
		Observed: w.Observed,
		Detail:   w.Detail,
	}
	return out
}

func witnessDetail(res *challenge.Result) string {
	if res == nil {
		return ""
	}
	if res.Witness != nil && res.Witness.Detail != "" {
		return res.Witness.Detail
	}
	if res.Diagnostics != "" {
		return res.Diagnostics
	}
	return string(res.FailureClass)
}
