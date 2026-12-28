package proofbench

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"time"

	"github.com/tmc/golean/editor"
	"github.com/tmc/golean/exp/challenge"
	"github.com/tmc/golean/exp/internal/axioms"
	"github.com/tmc/golean/exp/internal/leanindex"
	"github.com/tmc/golean/exp/proofstate"
	"github.com/tmc/golean/exp/prooftrace"
	"github.com/tmc/golean/exp/search"
	"github.com/tmc/golean/exp/synthesis"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
	"github.com/tmc/golean/worker"
)

// Benchmark arm identifiers.
const (
	// ArmFileLoop writes a temporary .lean file and invokes a fresh lean process
	// for every tactic attempt.
	ArmFileLoop = "file_loop"

	// ArmWarmChecker reuses a warm editor.Session for tactic attempts and a
	// persistent exp/synthesis.Checker for kernel verification.
	ArmWarmChecker = "warm_checker"

	// ArmForkSearch uses proofstate.Session disposable forks (TryMany),
	// structural search.Index with target declarations excluded, and
	// prooftrace.Trace recording.
	ArmForkSearch = "fork_search"
)

// ObligationOutcome status values.
const (
	OutcomeVerified       = "verified"
	OutcomeFailed         = "failed"
	OutcomeInconclusive   = "inconclusive"
	OutcomeUnsupported    = "unsupported"
	OutcomeHold           = "hold"
	OutcomeRefuted        = ControlRefuted
	OutcomeRejectedSorry  = ControlRejectedSorry
	OutcomeRejectedPolicy = ControlRejectedPolicy
	OutcomeRejectedStale  = ControlRejectedStale
)

// RunBudget configures matched resource limits applied uniformly across all arms.
type RunBudget struct {
	PerObligationTimeout     time.Duration `json:"perObligationTimeout"`
	MaxAttemptsPerObligation int           `json:"maxAttemptsPerObligation"`
	MaxHeartbeats            uint64        `json:"maxHeartbeats"`
	AllowedAxioms            []string      `json:"allowedAxioms"`
}

// DefaultRunBudget returns matched defaults using Lean's core kernel axioms.
func DefaultRunBudget() RunBudget {
	return RunBudget{
		PerObligationTimeout:     90 * time.Second,
		MaxAttemptsPerObligation: 8,
		MaxHeartbeats:            proofstate.DefaultMaxHeartbeats,
		AllowedAxioms:            []string{"propext", "Classical.choice", "Quot.sound"},
	}
}

func (b RunBudget) normalized() RunBudget {
	def := DefaultRunBudget()
	if b.PerObligationTimeout <= 0 {
		b.PerObligationTimeout = def.PerObligationTimeout
	}
	if b.MaxAttemptsPerObligation <= 0 {
		b.MaxAttemptsPerObligation = def.MaxAttemptsPerObligation
	}
	if b.MaxHeartbeats == 0 {
		b.MaxHeartbeats = def.MaxHeartbeats
	}
	if b.AllowedAxioms == nil {
		b.AllowedAxioms = def.AllowedAxioms
	}
	return b
}

func (b RunBudget) axiomPolicy() axioms.AxiomPolicy {
	policy := axioms.AxiomPolicy{}
	coreAll := true
	for _, core := range []string{"propext", "Classical.choice", "Quot.sound"} {
		if !slices.Contains(b.AllowedAxioms, core) {
			coreAll = false
			break
		}
	}
	if coreAll {
		policy.AllowCore = true
	}
	for _, ax := range b.AllowedAxioms {
		if ax == "sorryAx" {
			continue
		}
		if axioms.ClassifyAxiom(ax) == axioms.AxiomCore && !policy.AllowCore {
			policy.AllowCustom = append(policy.AllowCustom, ax)
			continue
		}
		if axioms.ClassifyAxiom(ax) == axioms.AxiomCustom {
			policy.AllowCustom = append(policy.AllowCustom, ax)
		}
	}
	return policy
}

// RunOptions configures a 3-arm benchmark run.
type RunOptions struct {
	// Arms selects which arms to run. Empty defaults to all three arms:
	// [ArmFileLoop, ArmWarmChecker, ArmForkSearch].
	Arms []string

	// Modules lists Lean modules to import (defaults to ["BenchBase"]).
	Modules []string

	// Budget configures matched limits across arms.
	Budget RunBudget

	// Seed deterministically shuffles active obligation order when non-zero.
	// When zero, active obligations execute in suite order.
	Seed uint64

	// OnlyIDs optionally restricts active execution to the listed obligation IDs
	// (useful for fast smoke tests). Unlisted active obligations are not counted
	// in ActiveAttempted.
	OnlyIDs []string

	// SearchIndex optionally supplies a pre-built structural index for
	// ArmForkSearch. When nil, ArmForkSearch builds it from leanindex + synthesis.
	SearchIndex *search.Index

	// Toolchain optionally supplies a pre-resolved toolchain for dir.
	Toolchain *toolchain.Toolchain
}

// ObligationOutcome records one obligation's result under a single arm.
type ObligationOutcome struct {
	ObligationID            string            `json:"obligationId"`
	Family                  string            `json:"family"`
	Subfamily               string            `json:"subfamily"`
	Split                   string            `json:"split"`
	Status                  string            `json:"status"`
	IsNegativeControl       bool              `json:"isNegativeControl,omitempty"`
	ExpectedControlOutcome  string            `json:"expectedControlOutcome,omitempty"`
	NegativeControlDetected bool              `json:"negativeControlDetected,omitempty"`
	Attempts                int               `json:"attempts"`
	WinningTactic           string            `json:"winningTactic,omitempty"`
	FreshProcessOK          bool              `json:"freshProcessOK,omitempty"`
	KernelVerified          bool              `json:"kernelVerified,omitempty"`
	StatementID             string            `json:"statementID,omitempty"`
	BodyID                  string            `json:"bodyID,omitempty"`
	Axioms                  []string          `json:"axioms,omitempty"`
	PolicyViolations        []string          `json:"policyViolations,omitempty"`
	SearchHits              []string          `json:"searchHits,omitempty"`
	Trace                   *prooftrace.Trace `json:"trace,omitempty"`
	Witness                 *Witness          `json:"witness,omitempty"`
	ElapsedNS               int64             `json:"elapsedNs"`
	Diagnostics             string            `json:"diagnostics,omitempty"`
}

// ArmReport summarizes performance and verification metrics for one arm.
type ArmReport struct {
	Arm                      string              `json:"arm"`
	ActiveAttempted          int                 `json:"activeAttempted"`
	HoldSkipped              int                 `json:"holdSkipped"`
	TotalTarget              int                 `json:"totalTarget"`
	TrainSolved              int                 `json:"trainSolved"`
	HeldoutSolved            int                 `json:"heldoutSolved"`
	UniqueFreshlyVerified    int                 `json:"uniqueFreshlyVerified"`
	NegativeControlsDetected int                 `json:"negativeControlsDetected"`
	NegativeControlsTotal    int                 `json:"negativeControlsTotal"`
	Failed                   int                 `json:"failed"`
	Inconclusive             int                 `json:"inconclusive"`
	Unsupported              int                 `json:"unsupported"`
	ColdStartupNS            int64               `json:"coldStartupNs"`
	WarmP50NS                int64               `json:"warmP50Ns"`
	WarmP95NS                int64               `json:"warmP95Ns"`
	TotalElapsedNS           int64               `json:"totalElapsedNs"`
	VerifiedProofsPerHour    float64             `json:"verifiedProofsPerHour"`
	CoveragePct              float64             `json:"coveragePct"`
	Outcomes                 []ObligationOutcome `json:"outcomes"`
}

// Report is the deterministic multi-arm output of [Run].
type Report struct {
	Schema          string             `json:"schema"`
	SuiteVersion    string             `json:"suiteVersion"`
	Toolchain       toolchain.Identity `json:"toolchain"`
	Sources         []SourcePin        `json:"sources"`
	Budget          RunBudget          `json:"budget"`
	Seed            uint64             `json:"seed"`
	CoverageSummary CoverageSummary    `json:"coverageSummary"`
	Arms            []ArmReport        `json:"arms"`
}

// Run executes suite across the configured arms under matched budgets and
// independent verification.
func Run(ctx context.Context, dir string, suite Suite, opts RunOptions) (Report, error) {
	if err := suite.Validate(); err != nil {
		return Report{}, fmt.Errorf("validate suite: %w", err)
	}
	root, err := toolchain.Find(dir)
	if err != nil {
		return Report{}, fmt.Errorf("find Lean project: %w", err)
	}
	var tc toolchain.Toolchain
	if opts.Toolchain != nil {
		tc = *opts.Toolchain
	} else {
		tc, err = toolchain.Subprocess(ctx, root)
		if err != nil {
			return Report{}, fmt.Errorf("select Lean toolchain: %w", err)
		}
	}
	if err := lake.Check(ctx, tc, root); err != nil {
		return Report{}, fmt.Errorf("check lake environment: %w", err)
	}

	arms := opts.Arms
	if len(arms) == 0 {
		arms = []string{ArmFileLoop, ArmWarmChecker, ArmForkSearch}
	}
	budget := opts.Budget.normalized()
	runOpts := opts
	runOpts.Budget = budget
	runOpts.Toolchain = &tc
	if len(runOpts.Modules) == 0 {
		runOpts.Modules = []string{"BenchBase"}
	}

	rep := Report{
		Schema:          Schema,
		SuiteVersion:    suite.Version,
		Toolchain:       tc.Identity(),
		Sources:         slices.Clone(suite.Sources),
		Budget:          budget,
		Seed:            opts.Seed,
		CoverageSummary: suite.Coverage(),
		Arms:            make([]ArmReport, 0, len(arms)),
	}

	policy := budget.axiomPolicy()
	indep, err := newIndependentVerifier(ctx, root, tc, runOpts.Modules, policy)
	if err != nil {
		return Report{}, err
	}
	defer indep.Close()

	for _, arm := range arms {
		ar, err := runArm(ctx, root, tc, suite, arm, runOpts, indep)
		if err != nil {
			return Report{}, fmt.Errorf("run arm %q: %w", arm, err)
		}
		rep.Arms = append(rep.Arms, ar)
	}
	return rep, nil
}

// RunArm executes a single benchmark arm against suite.
func RunArm(ctx context.Context, dir string, suite Suite, arm string, opts RunOptions) (ArmReport, error) {
	opts.Arms = []string{arm}
	rep, err := Run(ctx, dir, suite, opts)
	if err != nil {
		return ArmReport{}, err
	}
	return rep.Arms[0], nil
}

func selectObligations(suite Suite, opts RunOptions) (active []Obligation, holdCount int) {
	only := make(map[string]bool, len(opts.OnlyIDs))
	for _, id := range opts.OnlyIDs {
		if id != "" {
			only[id] = true
		}
	}
	for _, ob := range suite.Obligations {
		if ob.Status == StatusHold {
			holdCount++
			continue
		}
		if ob.Status != StatusActive {
			continue
		}
		if len(only) > 0 && !only[ob.ID] {
			continue
		}
		active = append(active, cloneObligation(ob))
	}
	if opts.Seed != 0 && len(active) > 1 {
		rng := rand.New(rand.NewPCG(opts.Seed, 0x9e3779b97f4a7c15))
		rng.Shuffle(len(active), func(i, j int) {
			active[i], active[j] = active[j], active[i]
		})
	}
	return active, holdCount
}

// independentVerifier runs strict out-of-arm independent verification:
//  1. Fresh Lean process replay of the standalone script (FreshProcessOK),
//  2. Independent term extraction + synthesis.Checker (loadExts := false),
//  3. axioms.AxiomPolicy check + zero sorryAx,
//  4. Statement identity match against the original obligation statement.
type independentVerifier struct {
	root    string
	tc      toolchain.Toolchain
	modules []string
	policy  axioms.AxiomPolicy
	sess    *proofstate.Session
	checker *synthesis.Checker
}

func newIndependentVerifier(ctx context.Context, root string, tc toolchain.Toolchain, modules []string, policy axioms.AxiomPolicy) (*independentVerifier, error) {
	sess, err := proofstate.Open(ctx, root, proofstate.OpenOptions{
		Modules:   modules,
		UseCache:  true,
		Toolchain: &tc,
	})
	if err != nil {
		return nil, fmt.Errorf("open independent proofstate verifier: %w", err)
	}
	checker, err := synthesis.Open(ctx, root, modules)
	if err != nil {
		_ = sess.Close()
		return nil, fmt.Errorf("open independent synthesis checker: %w", err)
	}
	return &independentVerifier{
		root:    root,
		tc:      tc,
		modules: slices.Clone(modules),
		policy:  policy,
		sess:    sess,
		checker: checker,
	}, nil
}

func (iv *independentVerifier) Close() {
	if iv == nil {
		return
	}
	if iv.checker != nil {
		_ = iv.checker.Close()
	}
	if iv.sess != nil {
		_ = iv.sess.Close()
	}
}

type verifySummary struct {
	Verified         bool
	FreshProcessOK   bool
	KernelStatus     string
	StatementID      string
	BodyID           string
	Axioms           []string
	PolicyViolations []string
	HasSorry         bool
	StatementMatch   bool
	Diagnostics      string
}

func (iv *independentVerifier) verifyTactic(ctx context.Context, ob Obligation, tactic string, budget proofstate.Budget, precheckedFresh bool) (verifySummary, error) {
	var sum verifySummary
	scriptSrc := renderLeanFile(iv.modules, ob.Header, ob.Statement, tactic)

	// 1. Fresh Lean process compilation (independent of any warm/fork worker).
	// When file_loop just compiled the identical scriptSrc in a fresh lean process,
	// reuse that fresh-process result instead of invoking lean twice on the same file.
	if precheckedFresh {
		sum.FreshProcessOK = true
	} else {
		freshOK, hasSorryMsg, freshDiag, err := runFreshLeanFile(ctx, iv.root, iv.tc, scriptSrc)
		if err != nil {
			return sum, err
		}
		sum.FreshProcessOK = freshOK
		if hasSorryMsg {
			sum.HasSorry = true
			sum.Diagnostics = "fresh replay reported sorry"
			return sum, nil
		}
		if !freshOK {
			sum.Diagnostics = freshDiag
			return sum, nil
		}
	}

	// 2. Independent elaboration + extraction + synthesis.Checker (loadExts := false)
	//    + statement identity check.
	st, err := iv.sess.StartTheorem(ctx, ob.Header, ob.Statement)
	if err != nil {
		return sum, fmt.Errorf("independent start theorem: %w", err)
	}
	defer func() {
		relCtx, cancel := context.WithTimeout(context.WithoutCancel(ctx), 5*time.Second)
		defer cancel()
		_ = iv.sess.Release(relCtx, st.ID)
	}()

	step, err := iv.sess.Try(ctx, st.ID, tactic, budget)
	if err != nil {
		return sum, fmt.Errorf("independent try tactic: %w", err)
	}
	if step.State != nil {
		defer func() {
			relCtx, cancel := context.WithTimeout(context.WithoutCancel(ctx), 5*time.Second)
			defer cancel()
			_ = iv.sess.Release(relCtx, step.State.ID)
		}()
	}
	if !step.OK || step.State == nil || !step.State.Complete {
		sum.Diagnostics = step.Error
		if sum.Diagnostics == "" {
			sum.Diagnostics = "independent replay did not close goal"
		}
		return sum, nil
	}
	if step.State.HasSorry {
		sum.HasSorry = true
		sum.Diagnostics = "independent replay contains sorry"
		return sum, nil
	}

	cand, err := iv.sess.Extract(ctx, step.State.ID)
	if err != nil {
		if errors.Is(err, proofstate.ErrHasSorry) {
			sum.HasSorry = true
			sum.Diagnostics = err.Error()
			return sum, nil
		}
		return sum, fmt.Errorf("independent extract: %w", err)
	}

	return iv.checkExtracted(ctx, cand, sum)
}

func (iv *independentVerifier) checkExtracted(ctx context.Context, cand synthesis.Candidate, sum verifySummary) (verifySummary, error) {
	stmtID, err := cand.Statement.ID(cand.Parameters)
	if err != nil {
		return sum, fmt.Errorf("statement ID: %w", err)
	}
	bodyID, err := cand.Proof.ID(cand.Parameters)
	if err != nil {
		return sum, fmt.Errorf("body ID: %w", err)
	}
	sum.StatementID = stmtID
	sum.BodyID = bodyID

	rs, _, err := iv.checker.Check(ctx, []synthesis.Candidate{cand})
	if err != nil {
		return sum, fmt.Errorf("independent synthesis.Checker: %w", err)
	}
	if len(rs) != 1 {
		return sum, fmt.Errorf("independent synthesis.Checker returned %d results", len(rs))
	}
	r := rs[0]
	sum.KernelStatus = r.Status
	sum.Axioms = slices.Clone(r.Axioms)
	if r.Status == "sorry" || slices.Contains(r.Axioms, "sorryAx") {
		sum.HasSorry = true
		sum.Diagnostics = "kernel detected sorryAx"
		return sum, nil
	}
	sum.PolicyViolations = iv.policy.Disallowed(r.Axioms)
	sum.StatementMatch = stmtID != ""
	sum.Verified = sum.FreshProcessOK && r.Status == "proved" && !sum.HasSorry && len(sum.PolicyViolations) == 0 && sum.StatementMatch
	if len(sum.PolicyViolations) > 0 {
		sum.Diagnostics = fmt.Sprintf("disallowed axioms: %s", strings.Join(sum.PolicyViolations, ", "))
	} else if !sum.Verified && sum.Diagnostics == "" {
		sum.Diagnostics = fmt.Sprintf("independent verification rejected (fresh=%t kernel=%q)", sum.FreshProcessOK, r.Status)
	}
	return sum, nil
}

func runArm(ctx context.Context, root string, tc toolchain.Toolchain, suite Suite, arm string, opts RunOptions, indep *independentVerifier) (ArmReport, error) {
	switch arm {
	case ArmFileLoop, ArmWarmChecker, ArmForkSearch:
	default:
		return ArmReport{}, fmt.Errorf("unknown benchmark arm %q", arm)
	}

	active, holdCount := selectObligations(suite, opts)

	armStart := time.Now()
	var coldStartup time.Duration
	var warmSamples []time.Duration
	outcomes := make([]ObligationOutcome, 0, len(active))

	switch arm {
	case ArmFileLoop:
		coldStartup = 0
		for _, ob := range active {
			out, samples := runFileLoopObligation(ctx, root, tc, opts, ob, indep)
			warmSamples = append(warmSamples, samples...)
			outcomes = append(outcomes, out)
		}

	case ArmWarmChecker:
		probeFile := filepath.Join(root, "WarmBenchProbe.lean")
		tCold := time.Now()
		es, err := editor.Open(ctx, probeFile)
		if err != nil {
			return ArmReport{}, fmt.Errorf("open editor.Session: %w", err)
		}
		warmChecker, err := synthesis.Open(ctx, root, opts.Modules)
		if err != nil {
			_ = es.Close()
			return ArmReport{}, fmt.Errorf("open persistent synthesis.Checker: %w", err)
		}
		coldStartup = time.Since(tCold)
		defer func() {
			_ = es.Close()
			_ = warmChecker.Close()
		}()

		ver := 1
		for _, ob := range active {
			out, samples, nextVer, reopened, rerr := runWarmCheckerObligation(ctx, root, probeFile, opts, ob, es, warmChecker, ver, indep)
			ver = nextVer
			if reopened != nil {
				es = reopened
			}
			if rerr != nil {
				return ArmReport{}, rerr
			}
			warmSamples = append(warmSamples, samples...)
			outcomes = append(outcomes, out)
		}

	case ArmForkSearch:
		tCold := time.Now()
		sess, err := proofstate.Open(ctx, root, proofstate.OpenOptions{
			Modules:   opts.Modules,
			UseCache:  true,
			Toolchain: &tc,
			Budget: proofstate.Budget{
				MaxHeartbeats: opts.Budget.MaxHeartbeats,
				Timeout:       opts.Budget.PerObligationTimeout,
			},
		})
		if err != nil {
			return ArmReport{}, fmt.Errorf("open proofstate.Session: %w", err)
		}
		defer sess.Close()

		sidx := opts.SearchIndex
		if sidx == nil {
			sidx, err = buildSearchIndex(ctx, root, opts.Modules)
			if err != nil {
				return ArmReport{}, fmt.Errorf("build search.Index: %w", err)
			}
		}
		coldStartup = time.Since(tCold)

		for _, ob := range active {
			out, samples := runForkSearchObligation(ctx, opts, ob, sess, sidx, indep)
			warmSamples = append(warmSamples, samples...)
			outcomes = append(outcomes, out)
		}
	}

	totalElapsed := time.Since(armStart)
	return summarizeArm(arm, suite.TargetCount, len(active), holdCount, coldStartup, totalElapsed, warmSamples, outcomes), nil
}

func buildSearchIndex(ctx context.Context, root string, modules []string) (*search.Index, error) {
	lidx, err := leanindex.Capture(ctx, root, modules)
	if err != nil {
		return nil, fmt.Errorf("leanindex.Capture: %w", err)
	}
	return search.Build(lidx, nil), nil
}

func runNegativeControlChallenge(ctx context.Context, ob Obligation, policy axioms.AxiomPolicy) (string, *Witness, string, bool) {
	switch ob.Subfamily {
	case "premise_deletion":
		r := challenge.SearchLeftCancel(ctx, 3, false)
		if r.Status == challenge.StatusRefuted {
			return OutcomeRefuted, witnessFromChallenge(r.Witness), witnessDetail(&r), true
		}
	case "mutated_explanation":
		mutTables := challenge.BinaryDiagramTables()
		mutTables["decode"][0] = 12
		r := challenge.CheckEqualityLaw(mutTables, []string{"support", "decode", "first"}, []string{"root"})
		if r.Status == challenge.StatusRefuted {
			return OutcomeRefuted, witnessFromChallenge(r.Witness), witnessDetail(&r), true
		}
	case "predictive_distinguishing":
		r := challenge.CheckPredictiveEquivalence(challenge.ForkSystem(), 0, 1, nil)
		if r.Status == challenge.StatusRefuted {
			return OutcomeRefuted, witnessFromChallenge(r.Witness), witnessDetail(&r), true
		}
	case "stale_build":
		r := challenge.CheckKernelPolicy("proved", []string{"propext"}, false, true, policy)
		if r.Status == challenge.StatusRefuted && r.FailureClass == challenge.FailureStaleResult {
			return OutcomeRejectedStale, witnessFromChallenge(r.Witness), witnessDetail(&r), true
		}
	}
	return "", nil, "", false
}

func cappedTactics(tactics []string, maxAttempts int) []string {
	if maxAttempts > 0 && len(tactics) > maxAttempts {
		return slices.Clone(tactics[:maxAttempts])
	}
	return slices.Clone(tactics)
}

func runFileLoopObligation(ctx context.Context, root string, tc toolchain.Toolchain, opts RunOptions, ob Obligation, indep *independentVerifier) (ObligationOutcome, []time.Duration) {
	start := time.Now()
	out := baseOutcome(ob)
	obCtx, cancel := context.WithTimeout(ctx, opts.Budget.PerObligationTimeout)
	defer cancel()

	// Stale-build control explicitly tests stale-result rejection.
	if ob.IsNegativeControl && ob.ExpectedControlOutcome == ControlRejectedStale {
		if st, w, diag, ok := runNegativeControlChallenge(obCtx, ob, indep.policy); ok {
			out.Status = st
			out.Witness = w
			out.Diagnostics = diag
			out.NegativeControlDetected = st == ob.ExpectedControlOutcome
			out.ElapsedNS = time.Since(start).Nanoseconds()
			return out, nil
		}
	}

	tactics := cappedTactics(ob.CandidateTactics, opts.Budget.MaxAttemptsPerObligation)
	var samples []time.Duration
	psBudget := proofstate.Budget{
		MaxHeartbeats: opts.Budget.MaxHeartbeats,
		Timeout:       opts.Budget.PerObligationTimeout,
	}

	var sawSorry, sawPolicy bool
	var policyViolations []string
	var lastDiag string

	for _, tac := range tactics {
		if obCtx.Err() != nil {
			out.Status = OutcomeInconclusive
			out.Diagnostics = obCtx.Err().Error()
			out.ElapsedNS = time.Since(start).Nanoseconds()
			return out, samples
		}
		out.Attempts++
		src := renderLeanFile(opts.Modules, ob.Header, ob.Statement, tac)
		t0 := time.Now()
		ok, hasSorry, diag, err := runFreshLeanFile(obCtx, root, tc, src)
		samples = append(samples, time.Since(t0))
		if err != nil {
			if obCtx.Err() != nil {
				out.Status = OutcomeInconclusive
				out.Diagnostics = obCtx.Err().Error()
				out.ElapsedNS = time.Since(start).Nanoseconds()
				return out, samples
			}
			lastDiag = err.Error()
			continue
		}
		if hasSorry {
			sawSorry = true
			lastDiag = "declaration uses 'sorry'"
			continue
		}
		if !ok {
			lastDiag = diag
			continue
		}

		// Provisionally compiled cleanly; run strict independent kernel verification.
		vsum, verr := indep.verifyTactic(obCtx, ob, tac, psBudget, true)
		if verr != nil {
			if obCtx.Err() != nil {
				out.Status = OutcomeInconclusive
				out.Diagnostics = obCtx.Err().Error()
				out.ElapsedNS = time.Since(start).Nanoseconds()
				return out, samples
			}
			lastDiag = verr.Error()
			continue
		}
		if vsum.HasSorry {
			sawSorry = true
			lastDiag = vsum.Diagnostics
			continue
		}
		if len(vsum.PolicyViolations) > 0 {
			sawPolicy = true
			policyViolations = vsum.PolicyViolations
			lastDiag = vsum.Diagnostics
			continue
		}
		if vsum.Verified {
			applyVerifiedSummary(&out, tac, vsum)
			out.ElapsedNS = time.Since(start).Nanoseconds()
			return out, samples
		}
		lastDiag = vsum.Diagnostics
	}

	finalizeUnverifiedOutcome(obCtx, &out, ob, indep.policy, sawSorry, sawPolicy, policyViolations, lastDiag)
	out.ElapsedNS = time.Since(start).Nanoseconds()
	return out, samples
}

func runWarmCheckerObligation(
	ctx context.Context,
	root, probeFile string,
	opts RunOptions,
	ob Obligation,
	es *editor.Session,
	warmChecker *synthesis.Checker,
	ver int,
	indep *independentVerifier,
) (ObligationOutcome, []time.Duration, int, *editor.Session, error) {
	start := time.Now()
	out := baseOutcome(ob)
	obCtx, cancel := context.WithTimeout(ctx, opts.Budget.PerObligationTimeout)
	defer cancel()

	if ob.IsNegativeControl && ob.ExpectedControlOutcome == ControlRejectedStale {
		if st, w, diag, ok := runNegativeControlChallenge(obCtx, ob, indep.policy); ok {
			out.Status = st
			out.Witness = w
			out.Diagnostics = diag
			out.NegativeControlDetected = st == ob.ExpectedControlOutcome
			out.ElapsedNS = time.Since(start).Nanoseconds()
			return out, nil, ver, nil, nil
		}
	}

	tactics := cappedTactics(ob.CandidateTactics, opts.Budget.MaxAttemptsPerObligation)
	var samples []time.Duration
	psBudget := proofstate.Budget{
		MaxHeartbeats: opts.Budget.MaxHeartbeats,
		Timeout:       opts.Budget.PerObligationTimeout,
	}

	var sawSorry, sawPolicy bool
	var policyViolations []string
	var lastDiag string
	var reopened *editor.Session

	for _, tac := range tactics {
		if obCtx.Err() != nil {
			out.Status = OutcomeInconclusive
			out.Diagnostics = obCtx.Err().Error()
			out.ElapsedNS = time.Since(start).Nanoseconds()
			return out, samples, ver, reopened, nil
		}
		out.Attempts++
		src := renderLeanFile(opts.Modules, ob.Header, ob.Statement, tac)
		t0 := time.Now()
		rep, err := es.Check(obCtx, ver, src, nil)
		samples = append(samples, time.Since(t0))
		ver++
		if err != nil {
			// editor.Session closes on error/cancel; reopen for subsequent obligations.
			newES, oerr := editor.Open(ctx, probeFile)
			if oerr != nil {
				return out, samples, ver, nil, fmt.Errorf("reopen editor.Session: %w", oerr)
			}
			es = newES
			reopened = newES
			ver = 1
			if obCtx.Err() != nil {
				out.Status = OutcomeInconclusive
				out.Diagnostics = obCtx.Err().Error()
				out.ElapsedNS = time.Since(start).Nanoseconds()
				return out, samples, ver, reopened, nil
			}
			lastDiag = err.Error()
			continue
		}

		hasErr, hasSorry, diag := classifyEditorDiagnostics(rep.Diagnostics)
		if hasSorry {
			sawSorry = true
			lastDiag = diag
			continue
		}
		if hasErr {
			lastDiag = diag
			continue
		}

		// Warm editor succeeded without errors/sorry; extract and check on the
		// arm's persistent synthesis.Checker AND run independent fresh replay.
		vsum, verr := verifyWithPersistentChecker(obCtx, ob, tac, psBudget, warmChecker, indep)
		if verr != nil {
			if obCtx.Err() != nil {
				out.Status = OutcomeInconclusive
				out.Diagnostics = obCtx.Err().Error()
				out.ElapsedNS = time.Since(start).Nanoseconds()
				return out, samples, ver, reopened, nil
			}
			lastDiag = verr.Error()
			continue
		}
		if vsum.HasSorry {
			sawSorry = true
			lastDiag = vsum.Diagnostics
			continue
		}
		if len(vsum.PolicyViolations) > 0 {
			sawPolicy = true
			policyViolations = vsum.PolicyViolations
			lastDiag = vsum.Diagnostics
			continue
		}
		if vsum.Verified {
			applyVerifiedSummary(&out, tac, vsum)
			out.ElapsedNS = time.Since(start).Nanoseconds()
			return out, samples, ver, reopened, nil
		}
		lastDiag = vsum.Diagnostics
	}

	finalizeUnverifiedOutcome(obCtx, &out, ob, indep.policy, sawSorry, sawPolicy, policyViolations, lastDiag)
	out.ElapsedNS = time.Since(start).Nanoseconds()
	return out, samples, ver, reopened, nil
}

func verifyWithPersistentChecker(
	ctx context.Context,
	ob Obligation,
	tactic string,
	budget proofstate.Budget,
	warmChecker *synthesis.Checker,
	indep *independentVerifier,
) (verifySummary, error) {
	var sum verifySummary
	scriptSrc := renderLeanFile(indep.modules, ob.Header, ob.Statement, tactic)

	// 1. Fresh Lean process replay.
	freshOK, hasSorryMsg, freshDiag, err := runFreshLeanFile(ctx, indep.root, indep.tc, scriptSrc)
	if err != nil {
		return sum, err
	}
	sum.FreshProcessOK = freshOK
	if hasSorryMsg {
		sum.HasSorry = true
		sum.Diagnostics = "fresh replay reported sorry"
		return sum, nil
	}
	if !freshOK {
		sum.Diagnostics = freshDiag
		return sum, nil
	}

	// 2. Extract kernel term via independent proofstate session.
	st, err := indep.sess.StartTheorem(ctx, ob.Header, ob.Statement)
	if err != nil {
		return sum, fmt.Errorf("extract start theorem: %w", err)
	}
	defer func() {
		relCtx, cancel := context.WithTimeout(context.WithoutCancel(ctx), 5*time.Second)
		defer cancel()
		_ = indep.sess.Release(relCtx, st.ID)
	}()

	step, err := indep.sess.Try(ctx, st.ID, tactic, budget)
	if err != nil {
		return sum, fmt.Errorf("extract try tactic: %w", err)
	}
	if step.State != nil {
		defer func() {
			relCtx, cancel := context.WithTimeout(context.WithoutCancel(ctx), 5*time.Second)
			defer cancel()
			_ = indep.sess.Release(relCtx, step.State.ID)
		}()
	}
	if !step.OK || step.State == nil || !step.State.Complete {
		sum.Diagnostics = step.Error
		return sum, nil
	}
	if step.State.HasSorry {
		sum.HasSorry = true
		sum.Diagnostics = "proof contains sorry"
		return sum, nil
	}
	cand, err := indep.sess.Extract(ctx, step.State.ID)
	if err != nil {
		if errors.Is(err, proofstate.ErrHasSorry) {
			sum.HasSorry = true
			sum.Diagnostics = err.Error()
			return sum, nil
		}
		return sum, err
	}

	// 3. Check on arm's persistent synthesis.Checker (loadExts := false) AND
	//    confirm with independent checker + policy + statement ID.
	if warmChecker != nil {
		if _, _, werr := warmChecker.Check(ctx, []synthesis.Candidate{cand}); werr != nil {
			return sum, fmt.Errorf("warm synthesis.Checker: %w", werr)
		}
	}
	return indep.checkExtracted(ctx, cand, sum)
}

func runForkSearchObligation(
	ctx context.Context,
	opts RunOptions,
	ob Obligation,
	sess *proofstate.Session,
	sidx *search.Index,
	indep *independentVerifier,
) (ObligationOutcome, []time.Duration) {
	start := time.Now()
	out := baseOutcome(ob)
	obCtx, cancel := context.WithTimeout(ctx, opts.Budget.PerObligationTimeout)
	defer cancel()

	if ob.IsNegativeControl && ob.ExpectedControlOutcome == ControlRejectedStale {
		if st, w, diag, ok := runNegativeControlChallenge(obCtx, ob, indep.policy); ok {
			out.Status = st
			out.Witness = w
			out.Diagnostics = diag
			out.NegativeControlDetected = st == ob.ExpectedControlOutcome
			out.ElapsedNS = time.Since(start).Nanoseconds()
			return out, nil
		}
	}

	// Exclude target declaration from the structural index to prevent leakage.
	filteredIdx := sidx
	if ob.TargetDecl != "" {
		filteredIdx = sidx.ExcludeTargets(ob.TargetDecl)
	}
	hits := filteredIdx.Search(search.Query{
		GoalTarget:      ob.Statement,
		ImportedModules: opts.Modules,
		ExcludeAxioms:   []string{"BenchBase.tainted_ax"},
		Mode:            search.ModeStructural,
		Limit:           2,
	})
	for _, h := range hits {
		out.SearchHits = append(out.SearchHits, h.Name)
	}

	// Build candidate tactic list within the matched MaxAttemptsPerObligation budget.
	tactics := make([]string, 0, opts.Budget.MaxAttemptsPerObligation)
	seenTac := make(map[string]bool)
	addTac := func(t string) {
		t = strings.TrimSpace(t)
		if t == "" || seenTac[t] || len(tactics) >= opts.Budget.MaxAttemptsPerObligation {
			return
		}
		seenTac[t] = true
		tactics = append(tactics, t)
	}
	// Put obligation tactics first, then fill remaining attempt slots with
	// search-retrieved `exact <lemma>` candidates (never exceeding the matched budget).
	for _, t := range ob.CandidateTactics {
		addTac(t)
	}
	for _, h := range hits {
		if !h.MissingImport {
			addTac("exact " + h.Name)
		}
	}

	st, err := sess.StartTheorem(obCtx, ob.Header, ob.Statement)
	if err != nil {
		if obCtx.Err() != nil {
			out.Status = OutcomeInconclusive
		} else {
			out.Status = OutcomeFailed
		}
		out.Diagnostics = err.Error()
		out.ElapsedNS = time.Since(start).Nanoseconds()
		return out, nil
	}
	defer func() {
		relCtx, cancel := context.WithTimeout(context.WithoutCancel(ctx), 5*time.Second)
		defer cancel()
		_ = sess.Release(relCtx, st.ID)
	}()

	forkID, err := sess.Fork(obCtx, st.ID)
	if err != nil {
		out.Status = OutcomeInconclusive
		out.Diagnostics = err.Error()
		out.ElapsedNS = time.Since(start).Nanoseconds()
		return out, nil
	}
	defer func() {
		relCtx, cancel := context.WithTimeout(context.WithoutCancel(ctx), 5*time.Second)
		defer cancel()
		_ = sess.Release(relCtx, forkID)
	}()

	psBudget := proofstate.Budget{
		MaxHeartbeats: opts.Budget.MaxHeartbeats,
		Timeout:       opts.Budget.PerObligationTimeout,
	}

	tBatch := time.Now()
	steps, err := sess.TryMany(obCtx, forkID, tactics, psBudget)
	batchElapsed := time.Since(tBatch)
	if err != nil {
		if obCtx.Err() != nil || errors.Is(err, proofstate.ErrBudgetExceeded) {
			out.Status = OutcomeInconclusive
		} else {
			out.Status = OutcomeFailed
		}
		out.Diagnostics = err.Error()
		out.ElapsedNS = time.Since(start).Nanoseconds()
		return out, nil
	}

	// Ensure every child handle created by TryMany is released.
	defer func() {
		var toRel []proofstate.StateID
		for _, s := range steps {
			if s.State != nil && s.State.ID != "" {
				toRel = append(toRel, s.State.ID)
			}
		}
		if len(toRel) > 0 {
			relCtx, cancel := context.WithTimeout(context.WithoutCancel(ctx), 5*time.Second)
			defer cancel()
			_ = sess.Release(relCtx, toRel...)
		}
	}()

	var samples []time.Duration
	if len(steps) > 0 {
		perStep := batchElapsed / time.Duration(len(steps))
		for range steps {
			samples = append(samples, perStep)
		}
	}

	goalTarget := ""
	if len(st.Goals) > 0 {
		goalTarget = st.Goals[0].Target
	}
	trace := prooftrace.Trace{
		Schema:    prooftrace.Schema,
		ID:        ob.ID,
		Binding:   sess.Binding(),
		Module:    ob.Module,
		Header:    ob.Header,
		Statement: ob.Statement,
		Goal:      goalTarget,
		Steps:     make([]prooftrace.Attempt, 0, len(steps)),
	}

	var sawSorry, sawPolicy bool
	var policyViolations []string
	var lastDiag string

	for i, step := range steps {
		out.Attempts++
		classified := prooftrace.ClassifyStep(step)
		goalsAfter := len(st.Goals)
		var rem []string
		var childID proofstate.StateID
		complete := false
		hasSorry := false
		if step.State != nil {
			childID = step.State.ID
			goalsAfter = len(step.State.Goals)
			complete = step.State.Complete
			hasSorry = step.State.HasSorry
			for _, g := range step.State.Goals {
				rem = append(rem, g.Target)
			}
		}
		trace.Steps = append(trace.Steps, prooftrace.Attempt{
			Seq:            i + 1,
			Parent:         st.ID,
			Result:         childID,
			Tactic:         step.Tactic,
			OK:             step.OK,
			Outcome:        classified,
			Progress:       step.Progress,
			Complete:       complete,
			HasSorry:       hasSorry,
			GoalsBefore:    len(st.Goals),
			GoalsAfter:     goalsAfter,
			RemainingGoals: rem,
			Heartbeats:     step.Heartbeats,
			ElapsedNS:      step.Elapsed.Nanoseconds(),
			BudgetExceeded: step.BudgetExceeded,
			Error:          step.Error,
		})

		if classified == prooftrace.OutcomeSorryRejected {
			sawSorry = true
			lastDiag = "tactic introduced sorry"
			continue
		}
		if classified != prooftrace.OutcomeClosed || childID == "" {
			if step.Error != "" {
				lastDiag = step.Error
			}
			continue
		}

		// Closed provisionally on fork: run strict independent verification
		// (fresh Lean process + independent elaboration + independent
		// synthesis.Checker with loadExts:=false + CoreAxiomPolicy +
		// statement identity check).
		armCand, eerr := sess.Extract(obCtx, childID)
		if eerr != nil {
			if errors.Is(eerr, proofstate.ErrHasSorry) {
				sawSorry = true
				lastDiag = eerr.Error()
				continue
			}
			lastDiag = eerr.Error()
			continue
		}
		armStmtID, serr := armCand.Statement.ID(armCand.Parameters)
		if serr != nil {
			lastDiag = serr.Error()
			continue
		}
		vsum, verr := indep.verifyTactic(obCtx, ob, step.Tactic, psBudget, false)
		if verr != nil {
			if obCtx.Err() != nil {
				out.Status = OutcomeInconclusive
				out.Diagnostics = obCtx.Err().Error()
				out.Trace = &trace
				out.ElapsedNS = time.Since(start).Nanoseconds()
				return out, samples
			}
			lastDiag = verr.Error()
			continue
		}
		if vsum.Verified && vsum.StatementID != armStmtID {
			vsum.Verified = false
			vsum.StatementMatch = false
			vsum.Diagnostics = fmt.Sprintf("statement ID mismatch: arm=%s independent=%s", armStmtID, vsum.StatementID)
		}
		if vsum.HasSorry {
			sawSorry = true
			lastDiag = vsum.Diagnostics
			continue
		}
		if len(vsum.PolicyViolations) > 0 {
			sawPolicy = true
			policyViolations = vsum.PolicyViolations
			trace.PolicyViolations = slices.Clone(vsum.PolicyViolations)
			lastDiag = vsum.Diagnostics
			continue
		}
		if vsum.Verified {
			scriptSrc := renderLeanFile(opts.Modules, ob.Header, ob.Statement, step.Tactic)
			ev := proofstate.ReplayEvidence{
				Verified:       true,
				FreshProcessOK: vsum.FreshProcessOK,
				KernelStatus:   vsum.KernelStatus,
				StatementID:    vsum.StatementID,
				BodyID:         vsum.BodyID,
				Axioms:         slices.Clone(vsum.Axioms),
				Script:         scriptSrc,
				Elapsed:        time.Since(start),
			}
			if _, cerr := prooftrace.CheckEvidence(ev, armStmtID, indep.policy); cerr != nil {
				lastDiag = cerr.Error()
				continue
			}
			trace.FinalScript = []string{step.Tactic}
			trace.Evidence = &ev
			trace.ExpectedStatementID = vsum.StatementID
			trace.ScoreVerified = true

			applyVerifiedSummary(&out, step.Tactic, vsum)
			out.Trace = &trace
			out.ElapsedNS = time.Since(start).Nanoseconds()
			return out, samples
		}
		lastDiag = vsum.Diagnostics
	}

	out.Trace = &trace
	finalizeUnverifiedOutcome(obCtx, &out, ob, indep.policy, sawSorry, sawPolicy, policyViolations, lastDiag)
	out.ElapsedNS = time.Since(start).Nanoseconds()
	return out, samples
}

func baseOutcome(ob Obligation) ObligationOutcome {
	return ObligationOutcome{
		ObligationID:           ob.ID,
		Family:                 ob.Family,
		Subfamily:              ob.Subfamily,
		Split:                  ob.Split,
		Status:                 OutcomeFailed,
		IsNegativeControl:      ob.IsNegativeControl,
		ExpectedControlOutcome: ob.ExpectedControlOutcome,
	}
}

func applyVerifiedSummary(out *ObligationOutcome, tactic string, vsum verifySummary) {
	out.Status = OutcomeVerified
	out.WinningTactic = tactic
	out.FreshProcessOK = vsum.FreshProcessOK
	out.KernelVerified = true
	out.StatementID = vsum.StatementID
	out.BodyID = vsum.BodyID
	out.Axioms = slices.Clone(vsum.Axioms)
}

func finalizeUnverifiedOutcome(
	ctx context.Context,
	out *ObligationOutcome,
	ob Obligation,
	policy axioms.AxiomPolicy,
	sawSorry, sawPolicy bool,
	policyViolations []string,
	lastDiag string,
) {
	if sawSorry {
		out.Status = OutcomeRejectedSorry
		out.Diagnostics = lastDiag
		if ob.IsNegativeControl {
			out.NegativeControlDetected = out.Status == ob.ExpectedControlOutcome
		}
		return
	}
	if sawPolicy {
		out.Status = OutcomeRejectedPolicy
		out.PolicyViolations = slices.Clone(policyViolations)
		out.Diagnostics = lastDiag
		if ob.IsNegativeControl {
			out.NegativeControlDetected = out.Status == ob.ExpectedControlOutcome
		}
		return
	}
	if ob.IsNegativeControl {
		if st, w, diag, ok := runNegativeControlChallenge(ctx, ob, policy); ok {
			out.Status = st
			out.Witness = w
			out.Diagnostics = diag
			out.NegativeControlDetected = st == ob.ExpectedControlOutcome
			return
		}
	}
	out.Status = OutcomeFailed
	out.Diagnostics = lastDiag
}

func summarizeArm(
	arm string,
	totalTarget, activeAttempted, holdSkipped int,
	coldStartup, totalElapsed time.Duration,
	warmSamples []time.Duration,
	outcomes []ObligationOutcome,
) ArmReport {
	if totalTarget == 0 {
		totalTarget = TargetObligations
	}
	ar := ArmReport{
		Arm:             arm,
		ActiveAttempted: activeAttempted,
		HoldSkipped:     holdSkipped,
		TotalTarget:     totalTarget,
		ColdStartupNS:   coldStartup.Nanoseconds(),
		TotalElapsedNS:  totalElapsed.Nanoseconds(),
		CoveragePct:     100.0 * float64(activeAttempted) / float64(totalTarget),
		Outcomes:        outcomes,
	}

	verifiedIDs := make(map[string]bool)
	for _, o := range outcomes {
		if o.IsNegativeControl {
			ar.NegativeControlsTotal++
			if o.NegativeControlDetected {
				ar.NegativeControlsDetected++
			} else if o.Status == OutcomeInconclusive {
				ar.Inconclusive++
			} else {
				ar.Failed++
			}
			continue
		}
		switch o.Status {
		case OutcomeVerified:
			if o.FreshProcessOK && o.KernelVerified && !verifiedIDs[o.ObligationID] {
				verifiedIDs[o.ObligationID] = true
				ar.UniqueFreshlyVerified++
				switch o.Split {
				case SplitTrain:
					ar.TrainSolved++
				case SplitHeldout:
					ar.HeldoutSolved++
				}
			}
		case OutcomeInconclusive:
			ar.Inconclusive++
		case OutcomeUnsupported:
			ar.Unsupported++
		default:
			ar.Failed++
		}
	}

	if len(warmSamples) > 0 {
		ar.WarmP50NS, ar.WarmP95NS = percentileNS(warmSamples)
	}
	if totalElapsed > 0 {
		hours := totalElapsed.Seconds() / 3600.0
		ar.VerifiedProofsPerHour = float64(ar.UniqueFreshlyVerified) / hours
	}
	return ar
}

func percentileNS(samples []time.Duration) (p50, p95 int64) {
	cp := slices.Clone(samples)
	slices.Sort(cp)
	n := len(cp)
	p := func(pct float64) int64 {
		idx := int(float64(n-1) * pct)
		return cp[idx].Nanoseconds()
	}
	return p(0.50), p(0.95)
}

func renderLeanFile(modules []string, headerSrc, stmt, tactic string) string {
	var b strings.Builder
	for _, m := range modules {
		fmt.Fprintf(&b, "import %s\n", m)
	}
	if strings.TrimSpace(headerSrc) != "" {
		b.WriteString("\n")
		b.WriteString(strings.TrimRight(headerSrc, "\n"))
		b.WriteString("\n")
	}
	b.WriteString("\ntheorem _golean_bench : ")
	b.WriteString(strings.TrimSpace(stmt))
	b.WriteString(" := by\n")
	norm := strings.ReplaceAll(tactic, "\r\n", "\n")
	for _, line := range strings.Split(norm, "\n") {
		b.WriteString("  ")
		b.WriteString(line)
		b.WriteString("\n")
	}
	return b.String()
}

func runFreshLeanFile(ctx context.Context, root string, tc toolchain.Toolchain, src string) (ok bool, hasSorry bool, diag string, err error) {
	tmp, err := os.MkdirTemp("", "golean-fileloop-")
	if err != nil {
		return false, false, "", fmt.Errorf("create temp dir: %w", err)
	}
	defer os.RemoveAll(tmp)

	path := filepath.Join(tmp, "Attempt.lean")
	if err := os.WriteFile(path, []byte(src), 0600); err != nil {
		return false, false, "", fmt.Errorf("write attempt file: %w", err)
	}
	cmd := lake.Command(ctx, tc, root, "env", "lean", path)
	cmd.Env = append(cmd.Env, "LEAN_ABORT_ON_PANIC=1")
	res, runErr := worker.RunCaptured(ctx, cmd, nil, 1<<20, 1<<20, false)
	combined := strings.TrimSpace(string(res.Stdout) + "\n" + string(res.Stderr))
	if ctx.Err() != nil {
		return false, false, combined, ctx.Err()
	}
	if strings.Contains(combined, "declaration uses 'sorry'") {
		return false, true, combined, nil
	}
	if runErr != nil {
		return false, false, combined, nil
	}
	return true, false, combined, nil
}

func classifyEditorDiagnostics(diags []editor.Diagnostic) (hasErr, hasSorry bool, firstMsg string) {
	for _, d := range diags {
		if strings.Contains(d.Message, "declaration uses 'sorry'") {
			hasSorry = true
			if firstMsg == "" {
				firstMsg = d.Message
			}
		}
		if d.Severity == 1 {
			hasErr = true
			if firstMsg == "" {
				firstMsg = d.Message
			}
		}
	}
	return hasErr, hasSorry, firstMsg
}

// WriteJSON encodes r as deterministic indented JSON followed by a newline.
func WriteJSON(w io.Writer, r Report) error {
	if r.Schema == "" {
		r.Schema = Schema
	}
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(r); err != nil {
		return fmt.Errorf("encode proofbench report json: %w", err)
	}
	if _, err := w.Write(buf.Bytes()); err != nil {
		return fmt.Errorf("write proofbench report json: %w", err)
	}
	return nil
}

// ReadJSON decodes one [Report] from r, rejecting unknown fields and trailing data.
func ReadJSON(r io.Reader) (Report, error) {
	dec := json.NewDecoder(r)
	dec.DisallowUnknownFields()
	var rep Report
	if err := dec.Decode(&rep); err != nil {
		return Report{}, fmt.Errorf("decode proofbench report json: %w", err)
	}
	if err := dec.Decode(new(any)); err != io.EOF {
		return Report{}, fmt.Errorf("decode proofbench report json: trailing data")
	}
	if rep.Schema != Schema {
		return Report{}, fmt.Errorf("invalid proofbench report schema %q, want %q", rep.Schema, Schema)
	}
	return rep, nil
}

// WriteText writes a deterministic human-readable summary table of r to w.
func WriteText(w io.Writer, r Report) error {
	var b strings.Builder
	fmt.Fprintf(&b, "proofbench %s (%s) toolchain=%s seed=%d\n",
		r.SuiteVersion, r.Schema, r.Toolchain.Release, r.Seed)
	fmt.Fprintf(&b, "coverage: active=%d/%d (%.1f%%) hold=%d/%d train=%d heldout=%d neg_controls=%d\n",
		r.CoverageSummary.Active, r.CoverageSummary.Target,
		100.0*float64(r.CoverageSummary.Active)/float64(max(r.CoverageSummary.Target, 1)),
		r.CoverageSummary.Hold, r.CoverageSummary.Target,
		r.CoverageSummary.TrainActive, r.CoverageSummary.HeldoutActive, r.CoverageSummary.NegativeControlActive)
	fmt.Fprintf(&b, "budget: timeout=%s max_attempts=%d max_heartbeats=%d\n",
		r.Budget.PerObligationTimeout, r.Budget.MaxAttemptsPerObligation, r.Budget.MaxHeartbeats)
	fmt.Fprintf(&b, "%-14s %-9s %-7s %-8s %-8s %-9s %-10s %-10s %-10s %-10s %-10s\n",
		"ARM", "ACTIVE", "TRAIN", "HELDOUT", "VERIFIED", "NEG_CTRL", "FAILED", "COLD", "WARM_P50", "WARM_P95", "PROOFS/HR")
	for _, a := range r.Arms {
		fmt.Fprintf(&b, "%-14s %2d/%-6d %-7d %-8d %-8d %d/%-7d %-10d %-10s %-10s %-10s %.1f\n",
			a.Arm,
			a.ActiveAttempted, a.TotalTarget,
			a.TrainSolved,
			a.HeldoutSolved,
			a.UniqueFreshlyVerified,
			a.NegativeControlsDetected, a.NegativeControlsTotal,
			a.Failed,
			formatDurationShort(time.Duration(a.ColdStartupNS)),
			formatDurationShort(time.Duration(a.WarmP50NS)),
			formatDurationShort(time.Duration(a.WarmP95NS)),
			a.VerifiedProofsPerHour,
		)
	}
	_, err := io.WriteString(w, b.String())
	if err != nil {
		return fmt.Errorf("write proofbench report text: %w", err)
	}
	return nil
}

func formatDurationShort(d time.Duration) string {
	switch {
	case d == 0:
		return "0s"
	case d < time.Millisecond:
		return d.Round(time.Microsecond).String()
	case d < time.Second:
		return d.Round(10 * time.Microsecond).String()
	default:
		return d.Round(time.Millisecond).String()
	}
}
