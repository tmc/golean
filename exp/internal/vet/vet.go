package vet

import (
	"cmp"
	"context"
	"fmt"
	"slices"
	"strings"
)

// SchemaVersion identifies the JSON report schema emitted by vet CLIs.
const SchemaVersion = "golean.vet/v1"

// Severity ranks the impact of a diagnostic finding.
type Severity string

const (
	SeverityInfo     Severity = "INFO"
	SeverityWarning  Severity = "WARNING"
	SeverityError    Severity = "ERROR"
	SeverityCritical Severity = "CRITICAL"
)

// Rank returns a numeric ordering where higher values mean more severe findings.
func (s Severity) Rank() int {
	switch s {
	case SeverityCritical:
		return 4
	case SeverityError:
		return 3
	case SeverityWarning:
		return 2
	case SeverityInfo:
		return 1
	default:
		return 0
	}
}

// Diagnostic is a single deterministic finding produced by an [Analyzer].
type Diagnostic struct {
	Rule        string   `json:"rule"`
	Severity    Severity `json:"severity"`
	File        string   `json:"file,omitempty"`
	Line        int      `json:"line,omitempty"`
	Symbol      string   `json:"symbol,omitempty"`
	Message     string   `json:"message"`
	Hint        string   `json:"hint,omitempty"`
	TrustImpact string   `json:"trust_impact,omitempty"`
}

// Format renders d in concise go-vet style: "file:line: rule [SEVERITY]: message".
func (d Diagnostic) Format() string {
	loc := d.File
	if loc == "" {
		loc = "<workspace>"
	}
	if d.Line > 0 {
		loc = fmt.Sprintf("%s:%d", loc, d.Line)
	}
	sym := ""
	if d.Symbol != "" {
		sym = " (" + d.Symbol + ")"
	}
	return fmt.Sprintf("%s: %s [%s]%s: %s", loc, d.Rule, d.Severity, sym, d.Message)
}

// Examined records the denominator of artifacts actually inspected during a run.
type Examined struct {
	LeanFiles    int `json:"lean_files,omitempty"`
	LeanModules  int `json:"lean_modules,omitempty"`
	Declarations int `json:"declarations,omitempty"`
	GoPackages   int `json:"go_packages,omitempty"`
	GoFiles      int `json:"go_files,omitempty"`
}

// TotalArtifacts reports the sum of inspected Lean files, Lean modules, and Go files.
func (e Examined) TotalArtifacts() int {
	return e.LeanFiles + e.LeanModules + e.GoFiles
}

// Summary tallies diagnostics by severity.
type Summary struct {
	Critical int `json:"critical"`
	Error    int `json:"error"`
	Warning  int `json:"warning"`
	Info     int `json:"info"`
	Total    int `json:"total"`
}

// Coverage describes the scope of a run. Complete means all requested
// checks ran with their required inputs, not that the project is verified.
type Coverage struct {
	Files       []string `json:"files"`
	Modules     []string `json:"modules"`
	Executed    []string `json:"executed"`
	Skipped     []string `json:"skipped,omitempty"`
	Limitations []string `json:"limitations,omitempty"`
	Complete    bool     `json:"complete"`
}

// Merge combines coverage from nested runs. Call Finalize on the report
// after recording all inputs and checks.
func (c *Coverage) Merge(other Coverage) {
	c.Files = append(c.Files, other.Files...)
	c.Modules = append(c.Modules, other.Modules...)
	c.Executed = append(c.Executed, other.Executed...)
	c.Skipped = append(c.Skipped, other.Skipped...)
	c.Limitations = append(c.Limitations, other.Limitations...)
}

// Report aggregates findings across one or more analyzers.
type Report struct {
	SchemaVersion string       `json:"schema_version"`
	Tool          string       `json:"tool"`
	Mode          string       `json:"mode"`
	Root          string       `json:"root,omitempty"`
	Coverage      Coverage     `json:"coverage"`
	Examined      Examined     `json:"examined"`
	Summary       Summary      `json:"summary"`
	Diagnostics   []Diagnostic `json:"diagnostics,omitempty"`
}

// NewReport creates an initialized report for tool, mode, and root.
func NewReport(tool, mode, root string) *Report {
	return &Report{
		SchemaVersion: SchemaVersion,
		Tool:          tool,
		Mode:          mode,
		Root:          root,
	}
}

// Add appends diagnostics to r and recomputes its summary.
func (r *Report) Add(ds ...Diagnostic) {
	r.Diagnostics = append(r.Diagnostics, ds...)
	r.Finalize()
}

// MergeExamined accumulates denominator counts from other into r.
func (r *Report) MergeExamined(other Examined) {
	r.Examined.LeanFiles += other.LeanFiles
	r.Examined.LeanModules += other.LeanModules
	r.Examined.Declarations += other.Declarations
	r.Examined.GoPackages += other.GoPackages
	r.Examined.GoFiles += other.GoFiles
}

// Finalize sorts diagnostics deterministically and recomputes [Report.Summary].
func (r *Report) Finalize() {
	c := &r.Coverage
	for _, list := range []*[]string{&c.Files, &c.Modules, &c.Executed, &c.Skipped, &c.Limitations} {
		slices.Sort(*list)
		*list = slices.Compact(*list)
	}
	c.Complete = len(c.Executed) > 0 && len(c.Limitations) == 0
	slices.SortFunc(r.Diagnostics, func(a, b Diagnostic) int {
		if c := cmp.Compare(b.Severity.Rank(), a.Severity.Rank()); c != 0 {
			return c
		}
		if c := cmp.Compare(a.File, b.File); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Line, b.Line); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Rule, b.Rule); c != 0 {
			return c
		}
		if c := cmp.Compare(a.Symbol, b.Symbol); c != 0 {
			return c
		}
		return cmp.Or(cmp.Compare(a.Message, b.Message), cmp.Compare(a.Hint, b.Hint), cmp.Compare(a.TrustImpact, b.TrustImpact), cmp.Compare(a.Severity, b.Severity))
	})
	var s Summary
	for _, d := range r.Diagnostics {
		switch d.Severity {
		case SeverityCritical:
			s.Critical++
		case SeverityError:
			s.Error++
		case SeverityWarning:
			s.Warning++
		case SeverityInfo:
			s.Info++
		}
		s.Total++
	}
	r.Summary = s
}

// HasAtLeast reports whether r contains any diagnostic with severity >= min.
func (r *Report) HasAtLeast(min Severity) bool {
	want := min.Rank()
	for _, d := range r.Diagnostics {
		if d.Severity.Rank() >= want {
			return true
		}
	}
	return false
}

// Target carries the workspace inputs passed to an [Analyzer].
type Target struct {
	LeanRoot string
	GoDirs   []string
	Fast     bool
}

// Analyzer checks one structural or soundness invariant over a [Target].
type Analyzer interface {
	Name() string
	Run(ctx context.Context, target Target) ([]Diagnostic, error)
}

// Func adapts a plain function into an [Analyzer].
type Func struct {
	Rule string
	Fn   func(ctx context.Context, target Target) ([]Diagnostic, error)
}

func (f Func) Name() string { return f.Rule }

func (f Func) Run(ctx context.Context, target Target) ([]Diagnostic, error) {
	if f.Fn == nil {
		return nil, fmt.Errorf("vet: analyzer %q has nil function", f.Rule)
	}
	return f.Fn(ctx, target)
}

// Run executes analyzers in order against target and returns a finalized report.
func Run(ctx context.Context, tool, mode string, target Target, analyzers ...Analyzer) (*Report, error) {
	rep := NewReport(tool, mode, target.LeanRoot)
	for _, a := range analyzers {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		ds, err := a.Run(ctx, target)
		if err != nil {
			return nil, fmt.Errorf("analyzer %s: %w", a.Name(), err)
		}
		rep.Coverage.Executed = append(rep.Coverage.Executed, a.Name())
		rep.Diagnostics = append(rep.Diagnostics, ds...)
	}
	rep.Finalize()
	return rep, nil
}

// FormatSummary returns a single-line human summary including denominators.
func (r *Report) FormatSummary() string {
	var b strings.Builder
	fmt.Fprintf(&b, "%s (%s): examined lean_files=%d lean_mods=%d decls=%d go_pkgs=%d go_files=%d | %d findings (critical=%d error=%d warning=%d info=%d)",
		r.Tool, r.Mode,
		r.Examined.LeanFiles, r.Examined.LeanModules, r.Examined.Declarations,
		r.Examined.GoPackages, r.Examined.GoFiles,
		r.Summary.Total, r.Summary.Critical, r.Summary.Error, r.Summary.Warning, r.Summary.Info)
	if r.Mode == "fast-preview" && r.Summary.Total == 0 {
		b.WriteString(" preview, no findings")
	}
	if len(r.Coverage.Limitations) > 0 {
		fmt.Fprintf(&b, " incomplete (%s)", strings.Join(r.Coverage.Limitations, "; "))
	}
	return b.String()
}
