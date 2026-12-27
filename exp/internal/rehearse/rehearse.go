package rehearse

import (
	"cmp"
	"context"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"github.com/tmc/golean/liblean"
)

// Schema identifies the JSON report schema emitted by [Run] and [WriteJSON].
const Schema = "golean.rehearse/v1"

// Status classifies the outcome of an individual rehearsal check or phase.
type Status string

const (
	StatusPassed              Status = "passed"
	StatusExpectedChange      Status = "expected_change"
	StatusFailed              Status = "failed"
	StatusIncomplete          Status = "incomplete"
	StatusSkipped             Status = "skipped"
	StatusMissingPrerequisite Status = "missing_prerequisite"
)

// Verdict summarizes the overall outcome of a rehearsal [Report].
type Verdict string

const (
	VerdictPassed                    Verdict = "passed"
	VerdictPassedWithExpectedChanges Verdict = "passed_with_expected_changes"
	VerdictFailed                    Verdict = "failed"
	VerdictIncompleteCoverage        Verdict = "incomplete_coverage"
	VerdictIncompletePrerequisites   Verdict = "incomplete_prerequisites"
)

// Options configures a dry-run Lean upgrade rehearsal.
type Options struct {
	// RepoRoot is the GoLean repository root, treated strictly read-only.
	// Empty defaults to the current working directory.
	RepoRoot string
	// From and To name the source and target Lean 4 release labels
	// (for example, "v4.36.0" and "v4.37.1").
	From string
	To   string
	// FromProfilePath and ToProfilePath optionally point to explicit candidate
	// toolchain profile JSON files validated against the local installation.
	FromProfilePath string
	ToProfilePath   string
	// LibgenDir is an explicit path to a trusted libgen checkout supporting
	// cmd/gen-lean -profile. Never auto-guessed; when empty or invalid,
	// regeneration and native phases record missing_prerequisite.
	LibgenDir string
	// SampleDir is an optional local Lean project to copy (excluding .lake and
	// .git) into isolated scratch directories for Phases 4 and 5. Empty defaults
	// to examples/hello inside RepoRoot.
	SampleDir string
	// SampleLakeDir names an optional Lake subdirectory under SampleDir.
	// Builds use this directory while copying the whole SampleDir tree.
	SampleLakeDir string
	// SampleModules lists Lean modules to build and inspect in SampleDir.
	// Empty defaults to ["Hello"] for examples/hello, or auto-discovers
	// [[lean_lib]] entries from lakefile.toml.
	SampleModules []string
	// SkipNative skips Phase 3 (native runtime and C comparison tests).
	SkipNative bool
	// SkipSample skips Phases 4 and 5 (sample build, inspection, audit, and
	// declaration diff).
	SkipSample bool
	// TrustSample explicitly permits executing lake build and Lean inspection on
	// a copied external SampleDir outside RepoRoot/examples/hello.
	TrustSample bool
	// IncludeCandidate scans local ~/.elan/toolchains (without fetching) and
	// reports installed unembedded candidate releases in the profile comparison.
	IncludeCandidate bool
}

// Check records one concrete verification item within a phase.
type Check struct {
	Name    string   `json:"name"`
	Status  Status   `json:"status"`
	Summary string   `json:"summary"`
	Details []string `json:"details,omitempty"`
}

// PhaseReport aggregates all checks and notes for one rehearsal phase.
type PhaseReport struct {
	ID      string   `json:"id"`
	Name    string   `json:"name"`
	Status  Status   `json:"status"`
	Summary string   `json:"summary"`
	Checks  []Check  `json:"checks"`
	Notes   []string `json:"notes,omitempty"`
}

// Summary tallies check outcomes across all rehearsal phases.
type Summary struct {
	Passed              int `json:"passed"`
	ExpectedChange      int `json:"expected_change"`
	Failed              int `json:"failed"`
	Incomplete          int `json:"incomplete"`
	Skipped             int `json:"skipped"`
	MissingPrerequisite int `json:"missing_prerequisite"`
	Total               int `json:"total"`
}

// Report is the deterministic, structured output of [Run].
type Report struct {
	Schema           string              `json:"schema"`
	Verdict          Verdict             `json:"verdict"`
	From             string              `json:"from"`
	To               string              `json:"to"`
	CheckedInRelease string              `json:"checkedInRelease"`
	Summary          Summary             `json:"summary"`
	Prerequisites    []Check             `json:"prerequisites,omitempty"`
	Phases           []PhaseReport       `json:"phases"`
	Profiles         *ProfileComparison  `json:"profiles,omitempty"`
	Surface          *SurfaceComparison  `json:"surface,omitempty"`
	Native           *NativeComparison   `json:"native,omitempty"`
	Sample           *SampleComparison   `json:"sample,omitempty"`
	DeclDiff         *DeclDiffComparison `json:"declDiff,omitempty"`
	Disclosures      []string            `json:"disclosures,omitempty"`
	Skips            []string            `json:"skips,omitempty"`
	Limitations      []string            `json:"limitations,omitempty"`
}

// HasFailures reports whether r contains any failed check.
func (r *Report) HasFailures() bool {
	return r != nil && r.Summary.Failed > 0
}

// HasIncomplete reports whether r recorded any incomplete-coverage check.
func (r *Report) HasIncomplete() bool {
	return r != nil && r.Summary.Incomplete > 0
}

// HasMissingPrerequisites reports whether r recorded any missing prerequisite.
func (r *Report) HasMissingPrerequisites() bool {
	return r != nil && r.Summary.MissingPrerequisite > 0
}

// ExitCode maps r to the CLI exit code:
//   - 0: no failed checks, no incomplete-coverage checks, and no missing prerequisites
//   - 1: one or more failed checks (or incomplete-coverage / missing prerequisites when strict is true)
//   - 2: incomplete coverage or missing prerequisites when strict is false (or nil report)
func (r *Report) ExitCode(strict bool) int {
	if r == nil {
		return 2
	}
	if r.HasFailures() {
		return 1
	}
	if r.HasIncomplete() || r.HasMissingPrerequisites() {
		if strict {
			return 1
		}
		return 2
	}
	return 0
}

// RollupStatus computes the phase-level status from a slice of checks using
// severity precedence: failed > incomplete > missing_prerequisite > expected_change > passed > skipped.
func RollupStatus(checks []Check) Status {
	if len(checks) == 0 {
		return StatusSkipped
	}
	var hasIncomplete, hasMissing, hasExpected, hasPassed bool
	for _, c := range checks {
		switch c.Status {
		case StatusFailed:
			return StatusFailed
		case StatusIncomplete:
			hasIncomplete = true
		case StatusMissingPrerequisite:
			hasMissing = true
		case StatusExpectedChange:
			hasExpected = true
		case StatusPassed:
			hasPassed = true
		}
	}
	switch {
	case hasIncomplete:
		return StatusIncomplete
	case hasMissing:
		return StatusMissingPrerequisite
	case hasExpected:
		return StatusExpectedChange
	case hasPassed:
		return StatusPassed
	default:
		return StatusSkipped
	}
}

// FinalizeReport deterministically sorts report fields, rolls up phase statuses,
// computes summary check counts, and assigns the overall [Verdict].
func FinalizeReport(r *Report) {
	if r == nil {
		return
	}
	if r.Schema == "" {
		r.Schema = Schema
	}
	if r.CheckedInRelease == "" {
		r.CheckedInRelease = liblean.HeaderRelease
	}

	sortChecks(r.Prerequisites)
	var sum Summary
	for i := range r.Phases {
		p := &r.Phases[i]
		sortChecks(p.Checks)
		p.Notes = sortCompact(p.Notes)
		p.Status = RollupStatus(p.Checks)
		for _, c := range p.Checks {
			sum.Total++
			switch c.Status {
			case StatusPassed:
				sum.Passed++
			case StatusExpectedChange:
				sum.ExpectedChange++
			case StatusFailed:
				sum.Failed++
			case StatusIncomplete:
				sum.Incomplete++
			case StatusSkipped:
				sum.Skipped++
			case StatusMissingPrerequisite:
				sum.MissingPrerequisite++
			}
		}
	}
	r.Summary = sum
	r.Disclosures = sortCompact(r.Disclosures)
	r.Skips = sortCompact(r.Skips)
	r.Limitations = sortCompact(r.Limitations)

	switch {
	case sum.Failed > 0:
		r.Verdict = VerdictFailed
	case sum.Incomplete > 0:
		r.Verdict = VerdictIncompleteCoverage
	case sum.MissingPrerequisite > 0:
		r.Verdict = VerdictIncompletePrerequisites
	case sum.ExpectedChange > 0:
		r.Verdict = VerdictPassedWithExpectedChanges
	default:
		r.Verdict = VerdictPassed
	}
}

// Run executes all five dry-run upgrade rehearsal phases for opts in isolated
// temporary directories and returns a finalized [Report].
func Run(ctx context.Context, opts Options) (*Report, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}

	if !ValidLakeDir(opts.SampleLakeDir) {
		return nil, fmt.Errorf("rehearse: invalid Lake subdirectory %q", opts.SampleLakeDir)
	}

	// Infer From / To labels from explicit profile files when omitted.
	if opts.From == "" && opts.FromProfilePath != "" {
		p, err := LoadCandidateProfile(opts.FromProfilePath)
		if err != nil {
			return nil, fmt.Errorf("rehearse: load -from-profile: %w", err)
		}
		opts.From = p.Release
	}
	if opts.To == "" && opts.ToProfilePath != "" {
		p, err := LoadCandidateProfile(opts.ToProfilePath)
		if err != nil {
			return nil, fmt.Errorf("rehearse: load -to-profile: %w", err)
		}
		opts.To = p.Release
	}
	opts.From = strings.TrimSpace(opts.From)
	opts.To = strings.TrimSpace(opts.To)
	if opts.From == "" || opts.To == "" {
		return nil, fmt.Errorf("rehearse: both -from and -to Lean release labels are required")
	}
	if !IsExactRelease(opts.From) {
		return nil, fmt.Errorf("rehearse: invalid -from release %q (expected exact release like v4.36.0)", opts.From)
	}
	if !IsExactRelease(opts.To) {
		return nil, fmt.Errorf("rehearse: invalid -to release %q (expected exact release like v4.37.1)", opts.To)
	}

	repoRoot := opts.RepoRoot
	if repoRoot == "" {
		repoRoot = "."
	}
	absRepo, err := filepath.Abs(repoRoot)
	if err != nil {
		return nil, fmt.Errorf("rehearse: resolve repo root: %w", err)
	}
	if _, err := os.Stat(filepath.Join(absRepo, "go.mod")); err != nil {
		return nil, fmt.Errorf("rehearse: repo root %s is missing go.mod: %w", absRepo, err)
	}
	if _, err := os.Stat(filepath.Join(absRepo, "liblean", "surface.json")); err != nil {
		return nil, fmt.Errorf("rehearse: repo root %s is missing liblean/surface.json: %w", absRepo, err)
	}
	opts.RepoRoot = absRepo

	tmpDir, err := os.MkdirTemp("", "golean-rehearse-*")
	if err != nil {
		return nil, fmt.Errorf("rehearse: create scratch directory: %w", err)
	}
	defer os.RemoveAll(tmpDir)

	rep := &Report{
		Schema:           Schema,
		From:             opts.From,
		To:               opts.To,
		CheckedInRelease: liblean.HeaderRelease,
	}

	// Phase 1: Prerequisites & Toolchain Profiles.
	p1, profComp, fromTC, toTC, p1Prereqs, p1Lims := runProfilePhase(ctx, absRepo, opts)
	rep.Profiles = profComp
	rep.Prerequisites = append(rep.Prerequisites, p1Prereqs...)
	rep.Limitations = append(rep.Limitations, p1Lims...)
	rep.Phases = append(rep.Phases, p1)

	// Phase 2: Binding Regeneration & ABI Surface Diff (libgen).
	p2, surfComp, surfArt, libgenPrereq, p2Skips, p2Lims := runSurfacePhase(ctx, absRepo, tmpDir, opts, profComp, fromTC, toTC)
	rep.Surface = surfComp
	rep.Prerequisites = append(rep.Prerequisites, libgenPrereq)
	rep.Skips = append(rep.Skips, p2Skips...)
	rep.Limitations = append(rep.Limitations, p2Lims...)
	rep.Phases = append(rep.Phases, p2)

	// Phase 3: Native Runtime & C Comparison Counts.
	p3, nativeComp, p3Skips, p3Lims := runNativePhase(ctx, absRepo, tmpDir, opts, profComp, fromTC, toTC, surfComp, surfArt)
	rep.Native = nativeComp
	rep.Skips = append(rep.Skips, p3Skips...)
	rep.Limitations = append(rep.Limitations, p3Lims...)
	rep.Phases = append(rep.Phases, p3)

	// Phases 4 & 5: Copied Sample Checks & Declaration Diff (leandiff).
	p4, sampleComp, p5, declComp, samplePrereq, sampleDisclosures, sampleSkips, sampleLims := runSampleAndDiffPhases(ctx, absRepo, tmpDir, opts, profComp, fromTC, toTC)
	rep.Sample = sampleComp
	rep.DeclDiff = declComp
	if samplePrereq.Name != "" {
		rep.Prerequisites = append(rep.Prerequisites, samplePrereq)
	}
	rep.Disclosures = append(rep.Disclosures, sampleDisclosures...)
	rep.Skips = append(rep.Skips, sampleSkips...)
	rep.Limitations = append(rep.Limitations, sampleLims...)
	rep.Phases = append(rep.Phases, p4, p5)

	FinalizeReport(rep)
	return rep, nil
}

func sortChecks(checks []Check) {
	for i := range checks {
		checks[i].Details = sortCompact(checks[i].Details)
	}
	slices.SortFunc(checks, func(a, b Check) int {
		return cmp.Or(cmp.Compare(a.Name, b.Name), cmp.Compare(a.Status, b.Status), cmp.Compare(a.Summary, b.Summary))
	})
}

func sortCompact(in []string) []string {
	if len(in) == 0 {
		return nil
	}
	out := slices.Clone(in)
	slices.Sort(out)
	return slices.Compact(out)
}

func setDiff(a, b []string) []string {
	if len(a) == 0 {
		return nil
	}
	bSet := make(map[string]struct{}, len(b))
	for _, s := range b {
		bSet[s] = struct{}{}
	}
	var out []string
	for _, s := range a {
		if _, ok := bSet[s]; !ok {
			out = append(out, s)
		}
	}
	return sortCompact(out)
}
