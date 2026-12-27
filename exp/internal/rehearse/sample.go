package rehearse

import (
	"bytes"
	"cmp"
	"context"
	"crypto/rand"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"

	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/environment"
	"github.com/tmc/golean/exp/internal/leandiff"
	"github.com/tmc/golean/exp/internal/leanvet"
	"github.com/tmc/golean/exp/internal/vet"
	"github.com/tmc/golean/internal/bind"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/liblean"
	"github.com/tmc/golean/toolchain"
)

// SampleSideResult captures Phase 4 inspection results on one isolated sample copy.
type SampleSideResult struct {
	Label            string              `json:"label"`
	LakeChecked      bool                `json:"lakeChecked"`
	CoreElaborated   bool                `json:"coreElaborated"`
	BuildPassed      bool                `json:"buildPassed"`
	DeclCount        int                 `json:"declCount"`
	ExportCount      int                 `json:"exportCount"`
	BindStatus       Status              `json:"bindStatus"`
	BindNote         string              `json:"bindNote,omitempty"`
	Leanvet          *LeanvetSideSummary `json:"leanvet,omitempty"`
	BuildSHA256ByMod map[string]string   `json:"buildSHA256ByMod,omitempty"`
	Error            string              `json:"error,omitempty"`
}

// LeanvetSideSummary condenses a [vet.Report] for one release side.
type LeanvetSideSummary struct {
	Complete     bool     `json:"complete"`
	LeanFiles    int      `json:"leanFiles"`
	LeanModules  int      `json:"leanModules"`
	Declarations int      `json:"declarations"`
	Critical     int      `json:"critical"`
	Error        int      `json:"error"`
	Warning      int      `json:"warning"`
	Info         int      `json:"info"`
	Total        int      `json:"total"`
	Findings     []string `json:"findings,omitempty"`
}

// EnvSummaryDiff compares [environment.Summary] rows across -from and -to.
type EnvSummaryDiff struct {
	FromDecls          int      `json:"fromDecls"`
	ToDecls            int      `json:"toDecls"`
	Added              []string `json:"added,omitempty"`
	Removed            []string `json:"removed,omitempty"`
	KindMismatches     []string `json:"kindMismatches,omitempty"`
	TypeMismatches     []string `json:"typeMismatches,omitempty"`
	AxiomMismatches    []string `json:"axiomMismatches,omitempty"`
	BuildSHA256Changed bool     `json:"buildSHA256Changed"`
}

// HasRegressions reports whether declaration names, kinds, types, or axioms drifted.
func (d EnvSummaryDiff) HasRegressions() bool {
	return len(d.Added) > 0 || len(d.Removed) > 0 ||
		len(d.KindMismatches) > 0 || len(d.TypeMismatches) > 0 || len(d.AxiomMismatches) > 0
}

// ExportChange describes an added, removed, or changed compiler export signature.
type ExportChange struct {
	Module string `json:"module"`
	Decl   string `json:"decl"`
	Before string `json:"before,omitempty"`
	After  string `json:"after,omitempty"`
}

// TypeLayoutChange describes an added, removed, or changed compiler type layout.
type TypeLayoutChange struct {
	Module string `json:"module"`
	Type   string `json:"type"`
	Before string `json:"before,omitempty"`
	After  string `json:"after,omitempty"`
}

// CompilerDiff compares [compiler.Description] exports and type layouts across releases.
type CompilerDiff struct {
	FromExports   int                `json:"fromExports"`
	ToExports     int                `json:"toExports"`
	AddedExports  []ExportChange     `json:"addedExports,omitempty"`
	RemovedExport []ExportChange     `json:"removedExports,omitempty"`
	ChangedExport []ExportChange     `json:"changedExports,omitempty"`
	LayoutChanges []TypeLayoutChange `json:"layoutChanges,omitempty"`
}

// HasChanges reports whether any export signature or type layout drifted.
func (d CompilerDiff) HasChanges() bool {
	return len(d.AddedExports) > 0 || len(d.RemovedExport) > 0 ||
		len(d.ChangedExport) > 0 || len(d.LayoutChanges) > 0
}

// LeanvetDiff summarizes severity deltas between -from and -to leanvet reports.
type LeanvetDiff struct {
	From          LeanvetSideSummary `json:"from"`
	To            LeanvetSideSummary `json:"to"`
	NewCritical   int                `json:"newCritical"`
	NewError      int                `json:"newError"`
	NewWarning    int                `json:"newWarning"`
	HasRegression bool               `json:"hasRegression"`
}

// SampleComparison holds Phase 4 sample inspection and audit comparisons.
type SampleComparison struct {
	SampleDir   string            `json:"sampleDir,omitempty"`
	Modules     []string          `json:"modules,omitempty"`
	Trusted     bool              `json:"trusted"`
	TrustReason string            `json:"trustReason,omitempty"`
	From        *SampleSideResult `json:"from,omitempty"`
	To          *SampleSideResult `json:"to,omitempty"`
	EnvDiff     *EnvSummaryDiff   `json:"envDiff,omitempty"`
	Compiler    *CompilerDiff     `json:"compiler,omitempty"`
	Leanvet     *LeanvetDiff      `json:"leanvet,omitempty"`
}

// DeclDiffRegression records a user-declaration semantic or trust regression in Phase 5.
type DeclDiffRegression struct {
	Module     string              `json:"module"`
	Name       string              `json:"name"`
	Categories []leandiff.Category `json:"categories"`
	Details    []string            `json:"details,omitempty"`
}

// DeclDiffStdlibChurn records stdlib-only transitive externDeps churn on an
// otherwise unchanged user declaration.
type DeclDiffStdlibChurn struct {
	Module       string   `json:"module"`
	Name         string   `json:"name"`
	AddedDeps    []string `json:"addedDeps,omitempty"`
	RemovedDeps  []string `json:"removedDeps,omitempty"`
	TrustChanges []string `json:"trustChanges"`
}

// StdlibModuleOrigin records verified on-disk standard-library provenance for
// one core Lean module (Init, Std, or Lean) in the rehearsed toolchains.
type StdlibModuleOrigin struct {
	Module    string `json:"module"`
	FromOlean string `json:"fromOlean,omitempty"`
	ToOlean   string `json:"toOlean,omitempty"`
}

// StdlibOriginEvidence proves that excluded external Lean dependencies belong
// to core standard library modules (Init, Std, or Lean) backed by installed
// toolchain .olean artifacts rather than symbol name prefixes alone.
type StdlibOriginEvidence struct {
	FromLibRoot       string                        `json:"fromLibRoot,omitempty"`
	ToLibRoot         string                        `json:"toLibRoot,omitempty"`
	FromSymbolModules map[string]string             `json:"fromSymbolModules,omitempty"`
	ToSymbolModules   map[string]string             `json:"toSymbolModules,omitempty"`
	VerifiedModules   map[string]StdlibModuleOrigin `json:"verifiedModules,omitempty"`
}

// DeclDiffIncomplete records missing required evidence or unverified
// dependencies that lack proven standard-library origin.
type DeclDiffIncomplete struct {
	Module              string   `json:"module,omitempty"`
	Name                string   `json:"name,omitempty"`
	UnavailableEvidence []string `json:"unavailableEvidence,omitempty"`
	UnverifiedDeps      []string `json:"unverifiedDeps,omitempty"`
	Reason              string   `json:"reason,omitempty"`
}

// DeclDiffStdlibExclusion discloses external standard-library dependencies
// deliberately excluded from full body inspection, together with their proven
// defining stdlib modules.
type DeclDiffStdlibExclusion struct {
	Module        string   `json:"module"`
	Name          string   `json:"name"`
	ExcludedDeps  []string `json:"excludedDeps"`
	StdlibModules []string `json:"stdlibModules"`
}

// DeclDiffComparison holds Phase 5 leandiff summary and classification.
type DeclDiffComparison struct {
	Status                 Status                    `json:"status"`
	Summary                leandiff.Summary          `json:"summary"`
	Complete               bool                      `json:"complete"`
	UnavailableEvidence    []string                  `json:"unavailableEvidence,omitempty"`
	MissingEvidence        []string                  `json:"missingEvidence,omitempty"`
	IncompleteCoverage     []DeclDiffIncomplete      `json:"incompleteCoverage,omitempty"`
	ExcludedStdlibCoverage []DeclDiffStdlibExclusion `json:"excludedStdlibCoverage,omitempty"`
	StdlibOrigins          []StdlibModuleOrigin      `json:"stdlibOrigins,omitempty"`
	Disclosures            []string                  `json:"disclosures,omitempty"`
	Regressions            []DeclDiffRegression      `json:"regressions,omitempty"`
	StdlibExternChurn      []DeclDiffStdlibChurn     `json:"stdlibExternChurn,omitempty"`
	NonRegressionChanges   []string                  `json:"nonRegressionChanges,omitempty"`
	BuildSHA256ChangedMod  []string                  `json:"buildSHA256ChangedModules,omitempty"`
	Report                 *leandiff.Report          `json:"report,omitempty"`
}

// IsTrustedSample enforces the trusted-build guard for Phases 4 and 5.
// Built-in examples/hello under repoRoot is trusted by default; any external
// sample path requires trustSample to be true.
func IsTrustedSample(repoRoot, sampleDir string, trustSample bool) (bool, string) {
	if sampleDir == "" {
		return false, "empty sample directory"
	}
	absSample := canonicalPath(sampleDir)
	absHello := canonicalPath(filepath.Join(repoRoot, "examples", "hello"))
	if absSample == absHello {
		return true, "built-in examples/hello"
	}
	if trustSample {
		return true, "explicitly trusted via -trust-sample"
	}
	return false, fmt.Sprintf("refusing untrusted external sample %s without -trust-sample", sampleDir)
}

func canonicalPath(p string) string {
	abs, err := filepath.Abs(p)
	if err != nil {
		return filepath.Clean(p)
	}
	if eval, err := filepath.EvalSymlinks(abs); err == nil {
		return filepath.Clean(eval)
	}
	return filepath.Clean(abs)
}

// ValidLakeDir reports whether dir is empty or a clean, slash-separated
// relative path suitable for a Lake root and a unified diff header.
func ValidLakeDir(dir string) bool {
	if dir == "" {
		return true
	}
	if !fs.ValidPath(dir) || dir == "." || !filepath.IsLocal(dir) || strings.ContainsAny(dir, "\\:\x00\t\r\n\"") {
		return false
	}
	for _, elem := range strings.Split(dir, "/") {
		if strings.EqualFold(elem, ".git") || strings.EqualFold(elem, ".lake") {
			return false
		}
	}
	return true
}

// CopySampleTree copies regular files from srcDir to dstDir while excluding
// .lake and .git entries, then writes dstDir/lakeDir/lean-toolchain pinned to
// release. It rejects symlinks and special files inside the sample instead
// of silently dropping source inputs.
func CopySampleTree(srcDir, dstDir, lakeDir, release string) error {
	if !ValidLakeDir(lakeDir) {
		return fmt.Errorf("copy sample tree: invalid Lake subdirectory %q", lakeDir)
	}
	if !IsExactRelease(release) {
		return fmt.Errorf("copy sample tree: invalid release %q", release)
	}
	srcDir = canonicalPath(srcDir)
	if isPathWithinRoot(dstDir, srcDir) {
		return fmt.Errorf("copy sample tree: destination inside source")
	}
	if err := os.MkdirAll(dstDir, 0700); err != nil {
		return fmt.Errorf("copy sample tree: mkdir %s: %w", dstDir, err)
	}
	err := filepath.WalkDir(srcDir, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		rel, err := filepath.Rel(srcDir, path)
		if err != nil {
			return err
		}
		if rel == "." {
			return nil
		}
		// Linked Git worktrees use a .git file pointing into the original repo.
		if d.Name() == ".lake" || d.Name() == ".git" {
			if d.IsDir() {
				return filepath.SkipDir
			}
			return nil
		}
		if d.IsDir() {
			return os.MkdirAll(filepath.Join(dstDir, rel), 0700)
		}
		if !d.Type().IsRegular() {
			return fmt.Errorf("unsupported non-regular input %s", rel)
		}
		data, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		return os.WriteFile(filepath.Join(dstDir, rel), data, 0600)
	})
	if err != nil {
		return fmt.Errorf("copy sample tree: %w", err)
	}
	pin := "leanprover/lean4:" + release + "\n"
	if err := os.WriteFile(filepath.Join(dstDir, lakeDir, "lean-toolchain"), []byte(pin), 0600); err != nil {
		return fmt.Errorf("copy sample tree: write lean-toolchain: %w", err)
	}
	return nil
}

// DiffEnvironmentSummaries compares environment.Summary slices per module across
// two releases, separating declaration drift from buildSHA256 changes.
func DiffEnvironmentSummaries(from, to map[string][]environment.Summary) EnvSummaryDiff {
	type key struct{ mod, name string }
	fMap := make(map[key]environment.Summary)
	tMap := make(map[key]environment.Summary)
	fSHAs := make(map[string]map[string]struct{})
	tSHAs := make(map[string]map[string]struct{})

	for mod, rows := range from {
		for _, r := range rows {
			fMap[key{mod, r.Name}] = r
			if r.Provenance.BuildSHA256 != "" {
				if fSHAs[mod] == nil {
					fSHAs[mod] = map[string]struct{}{}
				}
				fSHAs[mod][r.Provenance.BuildSHA256] = struct{}{}
			}
		}
	}
	for mod, rows := range to {
		for _, r := range rows {
			tMap[key{mod, r.Name}] = r
			if r.Provenance.BuildSHA256 != "" {
				if tSHAs[mod] == nil {
					tSHAs[mod] = map[string]struct{}{}
				}
				tSHAs[mod][r.Provenance.BuildSHA256] = struct{}{}
			}
		}
	}

	diff := EnvSummaryDiff{
		FromDecls: len(fMap),
		ToDecls:   len(tMap),
	}

	for k, fr := range fMap {
		tr, ok := tMap[k]
		label := k.mod + ":" + k.name
		if !ok {
			diff.Removed = append(diff.Removed, label)
			continue
		}
		if fr.Kind != tr.Kind {
			diff.KindMismatches = append(diff.KindMismatches, fmt.Sprintf("%s (%s -> %s)", label, fr.Kind, tr.Kind))
		}
		if fr.Type != tr.Type {
			diff.TypeMismatches = append(diff.TypeMismatches, fmt.Sprintf("%s (%s -> %s)", label, fr.Type, tr.Type))
		}
		fAx := sortCompact(fr.Axioms)
		tAx := sortCompact(tr.Axioms)
		if !slices.Equal(fAx, tAx) {
			diff.AxiomMismatches = append(diff.AxiomMismatches, fmt.Sprintf("%s ([%s] -> [%s])", label, strings.Join(fAx, ","), strings.Join(tAx, ",")))
		}
	}
	for k := range tMap {
		if _, ok := fMap[k]; !ok {
			diff.Added = append(diff.Added, k.mod+":"+k.name)
		}
	}

	for mod, fs := range fSHAs {
		ts := tSHAs[mod]
		if len(fs) != len(ts) {
			diff.BuildSHA256Changed = true
			break
		}
		for h := range fs {
			if _, ok := ts[h]; !ok {
				diff.BuildSHA256Changed = true
				break
			}
		}
	}

	diff.Added = sortCompact(diff.Added)
	diff.Removed = sortCompact(diff.Removed)
	diff.KindMismatches = sortCompact(diff.KindMismatches)
	diff.TypeMismatches = sortCompact(diff.TypeMismatches)
	diff.AxiomMismatches = sortCompact(diff.AxiomMismatches)
	return diff
}

// DiffCompilerDescriptions compares exported C signatures and type layouts
// across per-module [compiler.Description] values.
func DiffCompilerDescriptions(from, to map[string]*compiler.Description) CompilerDiff {
	type expKey struct{ mod, decl string }
	type typeKey struct{ mod, name string }

	fExp := make(map[expKey]string)
	tExp := make(map[expKey]string)
	fTypes := make(map[typeKey]string)
	tTypes := make(map[typeKey]string)

	for mod, d := range from {
		if d == nil {
			continue
		}
		for _, e := range d.Exports {
			fExp[expKey{mod, e.Decl}] = formatCompilerExport(e)
		}
		for _, td := range d.Types {
			fTypes[typeKey{mod, td.Name}] = formatTypeDefLayout(td)
		}
	}
	for mod, d := range to {
		if d == nil {
			continue
		}
		for _, e := range d.Exports {
			tExp[expKey{mod, e.Decl}] = formatCompilerExport(e)
		}
		for _, td := range d.Types {
			tTypes[typeKey{mod, td.Name}] = formatTypeDefLayout(td)
		}
	}

	diff := CompilerDiff{
		FromExports: len(fExp),
		ToExports:   len(tExp),
	}

	for k, before := range fExp {
		after, ok := tExp[k]
		if !ok {
			diff.RemovedExport = append(diff.RemovedExport, ExportChange{Module: k.mod, Decl: k.decl, Before: before})
		} else if before != after {
			diff.ChangedExport = append(diff.ChangedExport, ExportChange{Module: k.mod, Decl: k.decl, Before: before, After: after})
		}
	}
	for k, after := range tExp {
		if _, ok := fExp[k]; !ok {
			diff.AddedExports = append(diff.AddedExports, ExportChange{Module: k.mod, Decl: k.decl, After: after})
		}
	}

	for k, before := range fTypes {
		after, ok := tTypes[k]
		if !ok {
			diff.LayoutChanges = append(diff.LayoutChanges, TypeLayoutChange{Module: k.mod, Type: k.name, Before: before})
		} else if before != after {
			diff.LayoutChanges = append(diff.LayoutChanges, TypeLayoutChange{Module: k.mod, Type: k.name, Before: before, After: after})
		}
	}
	for k, after := range tTypes {
		if _, ok := fTypes[k]; !ok {
			diff.LayoutChanges = append(diff.LayoutChanges, TypeLayoutChange{Module: k.mod, Type: k.name, After: after})
		}
	}

	cmpExp := func(a, b ExportChange) int {
		return cmp.Or(cmp.Compare(a.Module, b.Module), cmp.Compare(a.Decl, b.Decl))
	}
	slices.SortFunc(diff.AddedExports, cmpExp)
	slices.SortFunc(diff.RemovedExport, cmpExp)
	slices.SortFunc(diff.ChangedExport, cmpExp)
	slices.SortFunc(diff.LayoutChanges, func(a, b TypeLayoutChange) int {
		return cmp.Or(cmp.Compare(a.Module, b.Module), cmp.Compare(a.Type, b.Type))
	})
	return diff
}

func formatCompilerExport(e compiler.Export) string {
	params := make([]string, len(e.Params))
	for i, p := range e.Params {
		params[i] = p.Name + ":" + p.Type.String()
	}
	return fmt.Sprintf("export=%s (%s) -> %s", e.Export, strings.Join(params, ", "), e.Ret.String())
}

func formatTypeDefLayout(td compiler.TypeDef) string {
	ctors := make([]string, len(td.Ctors))
	for i, c := range td.Ctors {
		fields := make([]string, len(c.Fields))
		for j, f := range c.Fields {
			fields[j] = fmt.Sprintf("%s:%s@%s(%d,%d,%d,%s)",
				f.Name, f.Type.String(), f.Layout.Kind, f.Layout.Index, f.Layout.Size, f.Layout.Offset, f.Layout.Type)
		}
		ctors[i] = fmt.Sprintf("%s(cidx=%d,size=%d,usize=%d,ssize=%d)[%s]",
			c.Name, c.Ctor.Cidx, c.Ctor.Size, c.Ctor.USize, c.Ctor.SSize, strings.Join(fields, ";"))
	}
	return fmt.Sprintf("ir=%s struct=%t ctors={%s}", td.IR, td.Structure, strings.Join(ctors, "|"))
}

// SummarizeLeanvet condenses a [vet.Report] into a [LeanvetSideSummary].
func SummarizeLeanvet(rep *vet.Report) LeanvetSideSummary {
	if rep == nil {
		return LeanvetSideSummary{}
	}
	s := LeanvetSideSummary{
		Complete:     rep.Coverage.Complete,
		LeanFiles:    rep.Examined.LeanFiles,
		LeanModules:  rep.Examined.LeanModules,
		Declarations: rep.Examined.Declarations,
		Critical:     rep.Summary.Critical,
		Error:        rep.Summary.Error,
		Warning:      rep.Summary.Warning,
		Info:         rep.Summary.Info,
		Total:        rep.Summary.Total,
	}
	for _, d := range rep.Diagnostics {
		s.Findings = append(s.Findings, d.Format())
	}
	return s
}

// CompareLeanvetReports compares two leanvet reports and flags any new ERROR or
// CRITICAL findings or incomplete coverage in to as a regression.
func CompareLeanvetReports(from, to *vet.Report) LeanvetDiff {
	fs := SummarizeLeanvet(from)
	ts := SummarizeLeanvet(to)
	diff := LeanvetDiff{
		From:        fs,
		To:          ts,
		NewCritical: max(0, ts.Critical-fs.Critical),
		NewError:    max(0, ts.Error-fs.Error),
		NewWarning:  max(0, ts.Warning-fs.Warning),
	}
	if !ts.Complete || diff.NewCritical > 0 || diff.NewError > 0 {
		diff.HasRegression = true
	}
	return diff
}

// ClassifyDeclDiff evaluates a Stage 2 [leandiff.Report] (optionally accompanied
// by its before and after snapshots for DependencyModules resolution) and
// classifies regressions, incomplete coverage, and verified stdlib exclusions.
//
// Missing required evidence (such as axioms, body, dependencies, kind,
// type_hashes, or trust_flags) and unverified dependencies without explicit
// standard-library origin proof are classified as [StatusIncomplete].
func ClassifyDeclDiff(rep *leandiff.Report, before, after *leandiff.Snapshot) DeclDiffComparison {
	return ClassifyDeclDiffWithOrigin(rep, before, after, nil)
}

// ClassifyDeclDiffWithOrigin behaves like [ClassifyDeclDiff] and additionally
// accepts toolchain-verified [StdlibOriginEvidence] mapping unverified external
// symbols to core standard-library modules backed by on-disk .olean files.
func ClassifyDeclDiffWithOrigin(rep *leandiff.Report, before, after *leandiff.Snapshot, origin *StdlibOriginEvidence) DeclDiffComparison {
	if rep == nil {
		return DeclDiffComparison{Status: StatusFailed}
	}
	comp := DeclDiffComparison{
		Summary:             rep.Summary,
		Complete:            rep.Complete,
		UnavailableEvidence: slices.Clone(rep.UnavailableEvidence),
		Report:              rep,
	}

	projectMods := collectProjectModules(rep, before, after)

	for _, m := range rep.Modules {
		if m.BuildSHA256Changed {
			comp.BuildSHA256ChangedMod = append(comp.BuildSHA256ChangedMod, m.Module)
		}
	}
	comp.BuildSHA256ChangedMod = sortCompact(comp.BuildSHA256ChangedMod)

	var reportMissingEv []string
	var allMissingEv []string
	for _, u := range rep.UnavailableEvidence {
		if u != "external_dependencies" {
			reportMissingEv = append(reportMissingEv, u)
			allMissingEv = append(allMissingEv, u)
		}
	}

	allExcludedDeps := make(map[string]struct{})
	allExcludedMods := make(map[string]struct{})
	accountedUnknownDecls := 0

	for _, d := range rep.Declarations {
		var regCats []leandiff.Category
		var regDetails []string
		isStdlibChurnOnly := false
		var stdlibAdded, stdlibRemoved []string

		for _, c := range d.Categories {
			switch c {
			case leandiff.CategoryAdded,
				leandiff.CategoryRemoved,
				leandiff.CategoryKindChanged,
				leandiff.CategoryStructuralTypeChange,
				leandiff.CategoryChangedDefinitionBehindTheorem,
				leandiff.CategoryDefinitionBodyChange,
				leandiff.CategoryProofBodyChange,
				leandiff.CategoryAxiomAdded,
				leandiff.CategoryAxiomRemoved:
				regCats = append(regCats, c)
				if c == leandiff.CategoryKindChanged {
					regDetails = append(regDetails, fmt.Sprintf("kind: %s -> %s", d.BeforeKind, d.AfterKind))
				}
				if c == leandiff.CategoryAxiomAdded && len(d.AddedAxioms) > 0 {
					regDetails = append(regDetails, "added axioms: "+strings.Join(d.AddedAxioms, ", "))
				}
				if c == leandiff.CategoryAxiomRemoved && len(d.RemovedAxioms) > 0 {
					regDetails = append(regDetails, "removed axioms: "+strings.Join(d.RemovedAxioms, ", "))
				}
				if c == leandiff.CategoryChangedDefinitionBehindTheorem && len(d.ChangedDeps) > 0 {
					regDetails = append(regDetails, "changed deps: "+strings.Join(d.ChangedDeps, ", "))
				}

			case leandiff.CategoryTrustFlagChange:
				if added, removed, ok := classifyStdlibExternDepsChurn(d, before, after, origin, projectMods); ok {
					isStdlibChurnOnly = true
					stdlibAdded = added
					stdlibRemoved = removed
				} else {
					regCats = append(regCats, c)
					regDetails = append(regDetails, d.TrustChanges...)
				}

			case leandiff.CategoryAlphaMetadataTypeChange, leandiff.CategoryPresentationOnly:
				comp.NonRegressionChanges = append(comp.NonRegressionChanges, fmt.Sprintf("%s:%s (%s)", d.Module, d.Name, c))
			}
		}

		// Audit missing required evidence and external/unverified dependencies.
		hasUnknownCat := d.HasCategory(leandiff.CategoryUnknownCoverage)
		if hasUnknownCat {
			accountedUnknownDecls++
		}
		if hasUnknownCat || len(d.UnavailableEvidence) > 0 || len(d.UnverifiedDeps) > 0 {
			var declMissingEv []string
			hasExtEv := false
			for _, u := range d.UnavailableEvidence {
				if u == "external_dependencies" {
					hasExtEv = true
				} else {
					declMissingEv = append(declMissingEv, u)
					allMissingEv = append(allMissingEv, u)
				}
			}

			var verifiedDeps []string
			var verifiedMods []string
			var unresolvedDeps []string
			for _, dep := range d.UnverifiedDeps {
				if mods, ok := verifyStdlibDepOrigin(d, dep, before, after, origin, projectMods); ok {
					verifiedDeps = append(verifiedDeps, dep)
					verifiedMods = append(verifiedMods, mods...)
					allExcludedDeps[dep] = struct{}{}
					for _, m := range mods {
						allExcludedMods[m] = struct{}{}
					}
				} else {
					unresolvedDeps = append(unresolvedDeps, dep)
				}
			}

			if len(verifiedDeps) > 0 {
				comp.ExcludedStdlibCoverage = append(comp.ExcludedStdlibCoverage, DeclDiffStdlibExclusion{
					Module:        d.Module,
					Name:          d.Name,
					ExcludedDeps:  sortCompact(verifiedDeps),
					StdlibModules: sortCompact(verifiedMods),
				})
			}

			declMissingEv = sortCompact(declMissingEv)
			unresolvedDeps = sortCompact(unresolvedDeps)

			var incEv []string
			incEv = append(incEv, declMissingEv...)
			var reasons []string
			if len(declMissingEv) > 0 {
				reasons = append(reasons, "missing required evidence: "+strings.Join(declMissingEv, ", "))
			}
			if len(unresolvedDeps) > 0 {
				incEv = append(incEv, "external_dependencies")
				reasons = append(reasons, "unresolved non-stdlib or unattributed dependencies: "+strings.Join(unresolvedDeps, ", "))
			} else if hasExtEv && len(d.UnverifiedDeps) == 0 {
				incEv = append(incEv, "external_dependencies")
				reasons = append(reasons, "external_dependencies unavailable without unverifiedDeps attribution")
			} else if hasUnknownCat && len(d.UnavailableEvidence) == 0 && len(d.UnverifiedDeps) == 0 {
				reasons = append(reasons, "unknown_coverage reported without evidence details")
			}
			if len(reasons) > 0 {
				comp.IncompleteCoverage = append(comp.IncompleteCoverage, DeclDiffIncomplete{
					Module:              d.Module,
					Name:                d.Name,
					UnavailableEvidence: sortCompact(incEv),
					UnverifiedDeps:      unresolvedDeps,
					Reason:              strings.Join(reasons, "; "),
				})
			}
		}

		if isStdlibChurnOnly && len(regCats) == 0 {
			comp.StdlibExternChurn = append(comp.StdlibExternChurn, DeclDiffStdlibChurn{
				Module:       d.Module,
				Name:         d.Name,
				AddedDeps:    stdlibAdded,
				RemovedDeps:  stdlibRemoved,
				TrustChanges: slices.Clone(d.TrustChanges),
			})
		}
		if len(regCats) > 0 {
			comp.Regressions = append(comp.Regressions, DeclDiffRegression{
				Module:     d.Module,
				Name:       d.Name,
				Categories: regCats,
				Details:    sortCompact(regDetails),
			})
		}
	}

	comp.MissingEvidence = sortCompact(allMissingEv)
	reportMissingEv = sortCompact(reportMissingEv)

	// Catch report-level missing evidence or unexplained incompleteness when no
	// declaration entry recorded it (for example, an empty Declarations list).
	if len(reportMissingEv) > 0 && len(comp.IncompleteCoverage) == 0 {
		comp.IncompleteCoverage = append(comp.IncompleteCoverage, DeclDiffIncomplete{
			UnavailableEvidence: reportMissingEv,
			Reason:              "report missing required evidence: " + strings.Join(reportMissingEv, ", "),
		})
	}
	if rep.Summary.Categories[leandiff.CategoryUnknownCoverage] > accountedUnknownDecls {
		comp.IncompleteCoverage = append(comp.IncompleteCoverage, DeclDiffIncomplete{
			UnavailableEvidence: sortCompact(rep.UnavailableEvidence),
			Reason: fmt.Sprintf("summary reports %d unknown_coverage declaration(s), but only %d declaration(s) were present for origin verification",
				rep.Summary.Categories[leandiff.CategoryUnknownCoverage], accountedUnknownDecls),
		})
	} else if (!rep.Complete || rep.Status == leandiff.StatusIncomplete) && len(comp.IncompleteCoverage) == 0 && len(comp.ExcludedStdlibCoverage) == 0 {
		comp.IncompleteCoverage = append(comp.IncompleteCoverage, DeclDiffIncomplete{
			UnavailableEvidence: sortCompact(rep.UnavailableEvidence),
			Reason:              "leandiff report is incomplete without verified standard-library exclusion evidence",
		})
	}

	comp.NonRegressionChanges = sortCompact(comp.NonRegressionChanges)
	slices.SortFunc(comp.Regressions, func(a, b DeclDiffRegression) int {
		return cmp.Or(cmp.Compare(a.Module, b.Module), cmp.Compare(a.Name, b.Name))
	})
	slices.SortFunc(comp.StdlibExternChurn, func(a, b DeclDiffStdlibChurn) int {
		return cmp.Or(cmp.Compare(a.Module, b.Module), cmp.Compare(a.Name, b.Name))
	})
	slices.SortFunc(comp.IncompleteCoverage, func(a, b DeclDiffIncomplete) int {
		return cmp.Or(cmp.Compare(a.Module, b.Module), cmp.Compare(a.Name, b.Name), cmp.Compare(a.Reason, b.Reason))
	})
	slices.SortFunc(comp.ExcludedStdlibCoverage, func(a, b DeclDiffStdlibExclusion) int {
		return cmp.Or(cmp.Compare(a.Module, b.Module), cmp.Compare(a.Name, b.Name))
	})

	if len(comp.ExcludedStdlibCoverage) > 0 {
		sortedMods := make([]string, 0, len(allExcludedMods))
		for m := range allExcludedMods {
			sortedMods = append(sortedMods, m)
		}
		slices.Sort(sortedMods)

		if origin != nil {
			for _, m := range sortedMods {
				if vm, ok := origin.VerifiedModules[m]; ok {
					comp.StdlibOrigins = append(comp.StdlibOrigins, vm)
				}
			}
			var roots []string
			if origin.FromLibRoot != "" {
				roots = append(roots, "from="+origin.FromLibRoot)
			}
			if origin.ToLibRoot != "" {
				roots = append(roots, "to="+origin.ToLibRoot)
			}
			rootNote := ""
			if len(roots) > 0 {
				rootNote = "; toolchain lib roots: " + strings.Join(roots, ", ")
			}
			comp.Disclosures = append(comp.Disclosures, fmt.Sprintf(
				"excluded external standard-library coverage for %d declaration(s): %d unique symbol(s) across %d verified toolchain stdlib module(s) (%s%s)",
				len(comp.ExcludedStdlibCoverage), len(allExcludedDeps), len(sortedMods), strings.Join(sortedMods, ", "), rootNote))
		} else {
			comp.Disclosures = append(comp.Disclosures, fmt.Sprintf(
				"excluded external standard-library coverage for %d declaration(s): %d unique symbol(s) across %d stdlib module(s) verified via snapshot dependencyModules (%s)",
				len(comp.ExcludedStdlibCoverage), len(allExcludedDeps), len(sortedMods), strings.Join(sortedMods, ", ")))
		}
	}
	comp.Disclosures = sortCompact(comp.Disclosures)

	switch {
	case len(comp.Regressions) > 0:
		comp.Status = StatusFailed
	case len(comp.IncompleteCoverage) > 0 || len(comp.MissingEvidence) > 0:
		comp.Status = StatusIncomplete
	case len(comp.StdlibExternChurn) > 0 || len(comp.NonRegressionChanges) > 0 ||
		len(comp.BuildSHA256ChangedMod) > 0 || len(comp.ExcludedStdlibCoverage) > 0:
		comp.Status = StatusExpectedChange
	default:
		comp.Status = StatusPassed
	}
	return comp
}

func collectProjectModules(rep *leandiff.Report, before, after *leandiff.Snapshot) map[string]bool {
	mods := make(map[string]bool)
	if rep != nil {
		for _, m := range rep.Modules {
			if m.Module != "" {
				mods[m.Module] = true
			}
		}
		for _, d := range rep.Declarations {
			if d.Module != "" {
				mods[d.Module] = true
			}
		}
	}
	if before != nil {
		for _, r := range before.Records {
			if r.Module != "" {
				mods[r.Module] = true
			}
		}
	}
	if after != nil {
		for _, r := range after.Records {
			if r.Module != "" {
				mods[r.Module] = true
			}
		}
	}
	return mods
}

func depReferencedInRecord(rec leandiff.Record, dep string) bool {
	return slices.Contains(rec.TransitiveDeps, dep) ||
		slices.Contains(rec.TypeTransitiveDeps, dep) ||
		slices.Contains(rec.TypeUses, dep) ||
		slices.Contains(rec.BodyUses, dep)
}

func verifyStdlibDepOrigin(
	d leandiff.DeclDiff,
	dep string,
	before, after *leandiff.Snapshot,
	origin *StdlibOriginEvidence,
	projectMods map[string]bool,
) ([]string, bool) {
	key := leandiff.Key{Module: d.Module, Name: d.Name}
	var bRec, aRec leandiff.Record
	var hasBRec, hasARec bool
	if before != nil {
		bRec, hasBRec = before.Record(key)
	}
	if after != nil {
		aRec, hasARec = after.Record(key)
	}

	bDepMod := ""
	if hasBRec {
		bDepMod = bRec.DependencyModules[dep]
		if bDepMod != "" && (!isStdlibModule(bDepMod) || projectMods[bDepMod]) {
			return nil, false
		}
	}
	aDepMod := ""
	if hasARec {
		aDepMod = aRec.DependencyModules[dep]
		if aDepMod != "" && (!isStdlibModule(aDepMod) || projectMods[aDepMod]) {
			return nil, false
		}
	}

	bRef := hasBRec && depReferencedInRecord(bRec, dep)
	aRef := hasARec && depReferencedInRecord(aRec, dep)

	if origin != nil {
		fromMod := origin.FromSymbolModules[dep]
		toMod := origin.ToSymbolModules[dep]
		if fromMod == "" && toMod == "" {
			return nil, false
		}
		if bRef && fromMod == "" {
			return nil, false
		}
		if aRef && toMod == "" {
			return nil, false
		}
		var mods []string
		if fromMod != "" {
			if !isStdlibModule(fromMod) || projectMods[fromMod] {
				return nil, false
			}
			vm, ok := origin.VerifiedModules[fromMod]
			if !ok || vm.FromOlean == "" {
				return nil, false
			}
			if origin.FromLibRoot != "" && !isPathWithinRoot(vm.FromOlean, origin.FromLibRoot) {
				return nil, false
			}
			mods = append(mods, fromMod)
		}
		if toMod != "" {
			if !isStdlibModule(toMod) || projectMods[toMod] {
				return nil, false
			}
			vm, ok := origin.VerifiedModules[toMod]
			if !ok || vm.ToOlean == "" {
				return nil, false
			}
			if origin.ToLibRoot != "" && !isPathWithinRoot(vm.ToOlean, origin.ToLibRoot) {
				return nil, false
			}
			mods = append(mods, toMod)
		}
		return sortCompact(mods), true
	}

	// Without toolchain StdlibOriginEvidence, require explicit non-project
	// stdlib attribution in Record.DependencyModules (never bare name prefixes).
	if bDepMod == "" && aDepMod == "" {
		return nil, false
	}
	if bRef && bDepMod == "" {
		return nil, false
	}
	if aRef && aDepMod == "" {
		return nil, false
	}
	var mods []string
	if bDepMod != "" {
		mods = append(mods, bDepMod)
	}
	if aDepMod != "" {
		mods = append(mods, aDepMod)
	}
	return sortCompact(mods), true
}

func classifyStdlibExternDepsChurn(
	d leandiff.DeclDiff,
	before, after *leandiff.Snapshot,
	origin *StdlibOriginEvidence,
	projectMods map[string]bool,
) (addedAll, removedAll []string, ok bool) {
	if len(d.TrustChanges) == 0 {
		return nil, nil, false
	}
	var bDepMods, aDepMods map[string]string
	key := leandiff.Key{Module: d.Module, Name: d.Name}
	if before != nil {
		if rec, ok := before.Record(key); ok {
			bDepMods = rec.DependencyModules
		}
	}
	if after != nil {
		if rec, ok := after.Record(key); ok {
			aDepMods = rec.DependencyModules
		}
	}

	for _, change := range d.TrustChanges {
		rest, hasPrefix := strings.CutPrefix(change, "externDeps: ")
		if !hasPrefix {
			// Direct flags (unsafe, extern, implementedBy, vacuity) and unsafeDeps /
			// implementedByDeps are never dismissed as stdlib extern churn.
			return nil, nil, false
		}
		lhs, rhs, hasArrow := strings.Cut(rest, " -> ")
		if !hasArrow {
			return nil, nil, false
		}
		beforeList := parseBracketList(lhs)
		afterList := parseBracketList(rhs)
		removed := setDiff(beforeList, afterList)
		added := setDiff(afterList, beforeList)
		for _, dep := range removed {
			if !isVerifiedStdlibExternSymbol(dep, bDepMods, aDepMods, origin, true, projectMods) {
				return nil, nil, false
			}
		}
		for _, dep := range added {
			if !isVerifiedStdlibExternSymbol(dep, aDepMods, bDepMods, origin, false, projectMods) {
				return nil, nil, false
			}
		}
		addedAll = append(addedAll, added...)
		removedAll = append(removedAll, removed...)
	}
	return sortCompact(addedAll), sortCompact(removedAll), true
}

func parseBracketList(s string) []string {
	s = strings.TrimSpace(s)
	s = strings.TrimPrefix(s, "[")
	s = strings.TrimSuffix(s, "]")
	if strings.TrimSpace(s) == "" {
		return nil
	}
	var out []string
	for _, part := range strings.Split(s, ",") {
		if p := strings.TrimSpace(part); p != "" {
			out = append(out, p)
		}
	}
	return out
}

func isVerifiedStdlibExternSymbol(
	sym string,
	primaryMods, fallbackMods map[string]string,
	origin *StdlibOriginEvidence,
	fromSide bool,
	projectMods map[string]bool,
) bool {
	if mod, ok := primaryMods[sym]; ok && mod != "" {
		return isStdlibModule(mod) && !projectMods[mod]
	}
	if mod, ok := fallbackMods[sym]; ok && mod != "" {
		return isStdlibModule(mod) && !projectMods[mod]
	}
	if origin != nil {
		var mod string
		if fromSide {
			mod = origin.FromSymbolModules[sym]
		} else {
			mod = origin.ToSymbolModules[sym]
		}
		if mod != "" && isStdlibModule(mod) && !projectMods[mod] {
			if vm, ok := origin.VerifiedModules[mod]; ok {
				if fromSide {
					return vm.FromOlean != ""
				}
				return vm.ToOlean != ""
			}
		}
	}
	return false
}

func isStdlibModule(mod string) bool {
	return mod == "Init" || strings.HasPrefix(mod, "Init.") ||
		mod == "Std" || strings.HasPrefix(mod, "Std.") ||
		mod == "Lean" || strings.HasPrefix(mod, "Lean.")
}

func isPathWithinRoot(path, root string) bool {
	if path == "" || root == "" {
		return false
	}
	rel, err := filepath.Rel(canonicalPath(root), canonicalPath(path))
	if err != nil {
		return false
	}
	return rel != ".." && !strings.HasPrefix(rel, ".."+string(filepath.Separator))
}

func moduleToOleanRelPath(mod string) string {
	parts := strings.Split(mod, ".")
	parts[len(parts)-1] += ".olean"
	return filepath.Join(parts...)
}

const stdlibOriginProbeLean = `import Lean

open Lean

unsafe def main (args : List String) : IO Unit := do
  let nonce :: modArgs := args | throw <| .userError "expected nonce and module names"
  initSearchPath (← findSysroot)
  let stdin ← IO.getStdin
  let raw ← stdin.readToEnd
  let reqJson ← IO.ofExcept (Json.parse raw)
  let symArr ← IO.ofExcept (reqJson.getObjValAs? (Array String) "symbols")
  let mut wanted : Std.HashSet String := {}
  for s in symArr do
    wanted := wanted.insert s
  let mut imports : Array Import := #[]
  for m in modArgs do
    let some nm := Syntax.decodeNameLit ("` + "`" + `" ++ m)
      | throw <| .userError s!"invalid module name {m}"
    imports := imports.push { module := nm }
  let env ← importModules imports {} (loadExts := false)
  let sysrootLib ← IO.FS.realPath ((← findSysroot) / "lib" / "lean")
  let mut symEntries : List (String × Json) := []
  let mut seenMods : Std.HashSet Name := {}
  for (name, _) in env.constants.map₁ do
    let s := name.toString
    if wanted.contains s then
      if let some idx := env.getModuleIdxFor? name then
        let mod := env.header.moduleNames[idx.toNat]!
        symEntries := (s, toJson mod.toString) :: symEntries
        seenMods := seenMods.insert mod
  let mut modEntries : List (String × Json) := []
  for mod in seenMods do
    let path ← IO.FS.realPath (← findOLean mod)
    modEntries := (mod.toString, toJson path.toString) :: modEntries
  let out := Json.mkObj [
    ("sysrootLib", toJson sysrootLib.toString),
    ("symbols", Json.mkObj symEntries),
    ("moduleOleans", Json.mkObj modEntries)
  ]
  IO.println s!"origin {nonce} {out.compress}"
`

type originProbeResponse struct {
	SysrootLib   string            `json:"sysrootLib"`
	Symbols      map[string]string `json:"symbols"`
	ModuleOleans map[string]string `json:"moduleOleans"`
}

func collectUnverifiedDeps(rep *leandiff.Report) []string {
	if rep == nil {
		return nil
	}
	var syms []string
	for _, d := range rep.Declarations {
		syms = append(syms, d.UnverifiedDeps...)
	}
	return sortCompact(syms)
}

// probeStdlibOriginEvidence resolves defining Lean modules and verifies on-disk
// toolchain stdlib .olean files under <tc.Root>/lib/lean for all unverified
// dependencies in rep.
func probeStdlibOriginEvidence(
	ctx context.Context,
	tmpDir string,
	fromTC, toTC *toolchain.Toolchain,
	fromDir, toDir string,
	modules []string,
	rep *leandiff.Report,
) (*StdlibOriginEvidence, error) {
	syms := collectUnverifiedDeps(rep)
	if len(syms) == 0 {
		return nil, nil
	}
	scriptPath := filepath.Join(tmpDir, "stdlib_origin_probe.lean")
	if err := os.WriteFile(scriptPath, []byte(stdlibOriginProbeLean), 0o600); err != nil {
		return nil, fmt.Errorf("write origin probe script: %w", err)
	}

	fromRoot, fromSyms, fromVerified, err := probeSideStdlibOrigins(ctx, scriptPath, fromTC, fromDir, modules, syms)
	if err != nil {
		return nil, fmt.Errorf("probe from stdlib origins: %w", err)
	}
	toRoot, toSyms, toVerified, err := probeSideStdlibOrigins(ctx, scriptPath, toTC, toDir, modules, syms)
	if err != nil {
		return nil, fmt.Errorf("probe to stdlib origins: %w", err)
	}

	verified := make(map[string]StdlibModuleOrigin)
	for mod, olean := range fromVerified {
		entry := verified[mod]
		entry.Module = mod
		entry.FromOlean = olean
		verified[mod] = entry
	}
	for mod, olean := range toVerified {
		entry := verified[mod]
		entry.Module = mod
		entry.ToOlean = olean
		verified[mod] = entry
	}

	return &StdlibOriginEvidence{
		FromLibRoot:       fromRoot,
		ToLibRoot:         toRoot,
		FromSymbolModules: fromSyms,
		ToSymbolModules:   toSyms,
		VerifiedModules:   verified,
	}, nil
}

func probeSideStdlibOrigins(
	ctx context.Context,
	scriptPath string,
	tc *toolchain.Toolchain,
	projectDir string,
	modules []string,
	symbols []string,
) (libRoot string, symMods map[string]string, verifiedOleans map[string]string, err error) {
	if tc == nil || tc.Root == "" {
		return "", nil, nil, fmt.Errorf("missing toolchain root")
	}
	libRoot = canonicalPath(filepath.Join(tc.Root, "lib", "lean"))
	info, statErr := os.Stat(libRoot)
	if statErr != nil || !info.IsDir() {
		return "", nil, nil, fmt.Errorf("toolchain stdlib root %s unavailable", libRoot)
	}

	var nonceBytes [12]byte
	if _, err := rand.Read(nonceBytes[:]); err != nil {
		return "", nil, nil, fmt.Errorf("generate nonce: %w", err)
	}
	nonce := hex.EncodeToString(nonceBytes[:])

	reqBody, err := json.Marshal(struct {
		Symbols []string `json:"symbols"`
	}{Symbols: symbols})
	if err != nil {
		return "", nil, nil, fmt.Errorf("marshal probe input: %w", err)
	}

	args := append([]string{"env", "lean", "--run", scriptPath, nonce}, modules...)
	cmd := lake.Command(ctx, *tc, projectDir, args...)
	cmd.Stdin = bytes.NewReader(reqBody)
	out, err := cmd.CombinedOutput()
	if err != nil {
		return "", nil, nil, fmt.Errorf("lake env lean origin probe failed: %w (%s)", err, strings.TrimSpace(string(out)))
	}

	prefix := "origin " + nonce + " "
	var payload string
	for _, line := range strings.Split(string(out), "\n") {
		if rest, ok := strings.CutPrefix(strings.TrimSpace(line), prefix); ok {
			payload = rest
			break
		}
	}
	if payload == "" {
		return "", nil, nil, fmt.Errorf("origin probe produced no matching response line")
	}

	var resp originProbeResponse
	if err := json.Unmarshal([]byte(payload), &resp); err != nil {
		return "", nil, nil, fmt.Errorf("decode origin probe response: %w", err)
	}
	if canonicalPath(resp.SysrootLib) != libRoot {
		return "", nil, nil, fmt.Errorf("origin probe sysroot %s does not match toolchain lib root %s", resp.SysrootLib, libRoot)
	}

	verifiedOleans = make(map[string]string)
	for mod, rawOlean := range resp.ModuleOleans {
		if !isStdlibModule(mod) {
			continue
		}
		expected := canonicalPath(filepath.Join(libRoot, moduleToOleanRelPath(mod)))
		actual := canonicalPath(rawOlean)
		if actual != expected || !isPathWithinRoot(actual, libRoot) {
			continue
		}
		fi, err := os.Stat(actual)
		if err != nil || !fi.Mode().IsRegular() {
			continue
		}
		verifiedOleans[mod] = actual
	}

	return libRoot, resp.Symbols, verifiedOleans, nil
}

func runSampleAndDiffPhases(
	ctx context.Context,
	repoRoot, tmpDir string,
	opts Options,
	prof *ProfileComparison,
	fromTC, toTC *toolchain.Toolchain,
) (PhaseReport, *SampleComparison, PhaseReport, *DeclDiffComparison, Check, []string, []string, []string) {
	p4 := PhaseReport{
		ID:   "sample_checks",
		Name: "Query, Compiler & Audit Checks on Copied Sample",
	}
	p5 := PhaseReport{
		ID:   "declaration_diff",
		Name: "Declaration Diff (leandiff)",
	}
	var disclosures, skips, limitations []string

	if opts.SkipSample {
		msg := "sample build, inspection, audit, and declaration diff skipped via -skip-sample"
		skips = append(skips, msg)
		p4.Checks = append(p4.Checks, Check{Name: "sample", Status: StatusSkipped, Summary: msg})
		p4.Status = StatusSkipped
		p4.Summary = msg
		p5.Checks = append(p5.Checks, Check{Name: "leandiff", Status: StatusSkipped, Summary: msg})
		p5.Status = StatusSkipped
		p5.Summary = msg
		return p4, nil, p5, nil, Check{}, disclosures, skips, limitations
	}

	sampleDir := opts.SampleDir
	defaultSample := false
	if sampleDir == "" {
		sampleDir = filepath.Join(repoRoot, "examples", "hello")
		defaultSample = true
	} else if !filepath.IsAbs(sampleDir) {
		candidateInRepo := filepath.Join(repoRoot, sampleDir)
		if _, err := os.Stat(candidateInRepo); err == nil {
			sampleDir = candidateInRepo
		} else if abs, err := filepath.Abs(sampleDir); err == nil {
			sampleDir = abs
		}
	}

	sampleRoot := sampleDir
	sampleDir = filepath.Join(sampleRoot, opts.SampleLakeDir)
	comp := &SampleComparison{SampleDir: sampleDir}
	info, err := os.Stat(sampleDir)
	if err != nil || !info.IsDir() {
		prereq := Check{
			Name:    "sample",
			Status:  StatusMissingPrerequisite,
			Summary: fmt.Sprintf("sample directory %s not found", sampleDir),
		}
		p4.Checks = append(p4.Checks, prereq)
		p4.Status = StatusMissingPrerequisite
		p4.Summary = prereq.Summary
		p5.Checks = append(p5.Checks, Check{
			Name:    "leandiff",
			Status:  StatusMissingPrerequisite,
			Summary: "declaration diff skipped: sample directory unavailable",
		})
		p5.Status = StatusMissingPrerequisite
		p5.Summary = "skipped: sample unavailable"
		return p4, comp, p5, nil, prereq, disclosures, skips, limitations
	}

	trusted, trustReason := IsTrustedSample(repoRoot, sampleDir, opts.TrustSample)
	comp.Trusted = trusted
	comp.TrustReason = trustReason
	if !trusted {
		skips = append(skips, trustReason)
		prereq := Check{
			Name:    "sample",
			Status:  StatusSkipped,
			Summary: trustReason,
		}
		p4.Checks = append(p4.Checks, Check{
			Name:    "sample_trust_guard",
			Status:  StatusSkipped,
			Summary: trustReason,
		})
		p4.Status = StatusSkipped
		p4.Summary = trustReason
		p5.Checks = append(p5.Checks, Check{
			Name:    "leandiff",
			Status:  StatusSkipped,
			Summary: "declaration diff skipped: " + trustReason,
		})
		p5.Status = StatusSkipped
		p5.Summary = "skipped by trusted-build guard"
		return p4, comp, p5, nil, prereq, disclosures, skips, limitations
	}

	modules := slices.Clone(opts.SampleModules)
	if len(modules) == 0 {
		if defaultSample {
			modules = []string{"Hello"}
		} else {
			modules = discoverSampleModules(sampleDir)
		}
	}
	modules = sortCompact(modules)
	comp.Modules = modules
	if len(modules) == 0 {
		prereq := Check{
			Name:    "sample",
			Status:  StatusMissingPrerequisite,
			Summary: fmt.Sprintf("no modules specified (-mod) and no [[lean_lib]] found in %s/lakefile.toml", sampleDir),
		}
		p4.Checks = append(p4.Checks, prereq)
		p4.Status = StatusMissingPrerequisite
		p4.Summary = prereq.Summary
		p5.Checks = append(p5.Checks, Check{
			Name:    "leandiff",
			Status:  StatusMissingPrerequisite,
			Summary: "declaration diff skipped: no sample modules configured",
		})
		p5.Status = StatusMissingPrerequisite
		p5.Summary = "skipped: no sample modules"
		return p4, comp, p5, nil, prereq, disclosures, skips, limitations
	}

	samplePrereq := Check{
		Name:    "sample",
		Status:  StatusPassed,
		Summary: fmt.Sprintf("trusted sample %s (%s; modules=%s)", sampleDir, trustReason, strings.Join(modules, ",")),
	}

	fromRoot := filepath.Join(tmpDir, "sample-from")
	toRoot := filepath.Join(tmpDir, "sample-to")
	fromCopy := filepath.Join(fromRoot, opts.SampleLakeDir)
	toCopy := filepath.Join(toRoot, opts.SampleLakeDir)

	fromRun := runSampleSide(ctx, "from", sampleRoot, fromRoot, opts.SampleLakeDir, modules, prof.From, fromTC)
	toRun := runSampleSide(ctx, "to", sampleRoot, toRoot, opts.SampleLakeDir, modules, prof.To, toTC)

	comp.From = &fromRun.result
	comp.To = &toRun.result
	p4.Checks = append(p4.Checks, fromRun.checks...)
	p4.Checks = append(p4.Checks, toRun.checks...)
	skips = append(skips, fromRun.skips...)
	skips = append(skips, toRun.skips...)

	// Cross-release sample comparisons.
	if fromRun.envSummaries != nil && toRun.envSummaries != nil {
		envDiff := DiffEnvironmentSummaries(fromRun.envSummaries, toRun.envSummaries)
		comp.EnvDiff = &envDiff
		status := StatusPassed
		summary := fmt.Sprintf("environment summaries identical (%d declarations)", envDiff.ToDecls)
		var details []string
		if envDiff.HasRegressions() {
			status = StatusFailed
			summary = fmt.Sprintf("environment declaration drift: +%d/-%d, kind=%d type=%d axiom=%d",
				len(envDiff.Added), len(envDiff.Removed), len(envDiff.KindMismatches), len(envDiff.TypeMismatches), len(envDiff.AxiomMismatches))
			details = append(details, envDiff.Added...)
			details = append(details, envDiff.Removed...)
			details = append(details, envDiff.KindMismatches...)
			details = append(details, envDiff.TypeMismatches...)
			details = append(details, envDiff.AxiomMismatches...)
		} else if envDiff.BuildSHA256Changed {
			status = StatusExpectedChange
			summary = fmt.Sprintf("environment declarations identical (%d decls); provenance/buildSHA256 changed across releases", envDiff.ToDecls)
		}
		p4.Checks = append(p4.Checks, Check{
			Name:    "sample_env_diff",
			Status:  status,
			Summary: summary,
			Details: details,
		})
	}

	if fromRun.compilerDescs != nil && toRun.compilerDescs != nil {
		cDiff := DiffCompilerDescriptions(fromRun.compilerDescs, toRun.compilerDescs)
		comp.Compiler = &cDiff
		status := StatusPassed
		summary := fmt.Sprintf("compiler exports & layouts identical (%d exports)", cDiff.ToExports)
		var details []string
		if cDiff.HasChanges() {
			status = StatusFailed
			summary = fmt.Sprintf("compiler export/layout drift: +%d/-%d/~%d exports, %d layout changes",
				len(cDiff.AddedExports), len(cDiff.RemovedExport), len(cDiff.ChangedExport), len(cDiff.LayoutChanges))
			for _, e := range cDiff.AddedExports {
				details = append(details, fmt.Sprintf("+ export %s:%s %s", e.Module, e.Decl, e.After))
			}
			for _, e := range cDiff.RemovedExport {
				details = append(details, fmt.Sprintf("- export %s:%s %s", e.Module, e.Decl, e.Before))
			}
			for _, e := range cDiff.ChangedExport {
				details = append(details, fmt.Sprintf("~ export %s:%s %s -> %s", e.Module, e.Decl, e.Before, e.After))
			}
			for _, l := range cDiff.LayoutChanges {
				details = append(details, fmt.Sprintf("~ layout %s:%s %s -> %s", l.Module, l.Type, l.Before, l.After))
			}
		}
		p4.Checks = append(p4.Checks, Check{
			Name:    "sample_compiler_diff",
			Status:  status,
			Summary: summary,
			Details: details,
		})
	}

	if fromRun.vetReport != nil && toRun.vetReport != nil {
		vDiff := CompareLeanvetReports(fromRun.vetReport, toRun.vetReport)
		comp.Leanvet = &vDiff
		status := StatusPassed
		summary := fmt.Sprintf("leanvet clean: from=%d findings, to=%d findings (complete=%t)", vDiff.From.Total, vDiff.To.Total, vDiff.To.Complete)
		var details []string
		if vDiff.HasRegression {
			status = StatusFailed
			summary = fmt.Sprintf("leanvet regression in %s: new critical=%d new error=%d complete=%t",
				opts.To, vDiff.NewCritical, vDiff.NewError, vDiff.To.Complete)
			details = append(details, vDiff.To.Findings...)
		} else if vDiff.NewWarning > 0 {
			status = StatusExpectedChange
			summary = fmt.Sprintf("leanvet warnings increased in %s (+%d warning(s))", opts.To, vDiff.NewWarning)
			details = append(details, vDiff.To.Findings...)
		}
		p4.Checks = append(p4.Checks, Check{
			Name:    "sample_leanvet_diff",
			Status:  status,
			Summary: summary,
			Details: details,
		})
	}

	p4.Status = RollupStatus(p4.Checks)
	p4.Summary = fmt.Sprintf("sample=%s modules=%s", filepath.Base(sampleDir), strings.Join(modules, ","))

	// Phase 5: Declaration Diff (leandiff) on the two built isolated sample copies.
	if fromRun.result.BuildPassed && toRun.result.BuildPassed && fromTC != nil && toTC != nil {
		beforeSnap, errFrom := leandiff.CaptureWithToolchain(ctx, fromTC, fromCopy, modules)
		if errFrom != nil {
			p5.Checks = append(p5.Checks, Check{
				Name:    "leandiff_capture_from",
				Status:  StatusFailed,
				Summary: fmt.Sprintf("leandiff capture failed for %s: %v", opts.From, errFrom),
			})
			p5.Status = StatusFailed
			p5.Summary = "failed capturing -from snapshot"
			return p4, comp, p5, nil, samplePrereq, disclosures, skips, limitations
		}
		afterSnap, errTo := leandiff.CaptureWithToolchain(ctx, toTC, toCopy, modules)
		if errTo != nil {
			p5.Checks = append(p5.Checks, Check{
				Name:    "leandiff_capture_to",
				Status:  StatusFailed,
				Summary: fmt.Sprintf("leandiff capture failed for %s: %v", opts.To, errTo),
			})
			p5.Status = StatusFailed
			p5.Summary = "failed capturing -to snapshot"
			return p4, comp, p5, nil, samplePrereq, disclosures, skips, limitations
		}
		diffRep, err := leandiff.Compare(beforeSnap, afterSnap)
		if err != nil {
			p5.Checks = append(p5.Checks, Check{
				Name:    "leandiff_compare",
				Status:  StatusFailed,
				Summary: fmt.Sprintf("leandiff compare failed: %v", err),
			})
			p5.Status = StatusFailed
			p5.Summary = "leandiff compare failed"
			return p4, comp, p5, nil, samplePrereq, disclosures, skips, limitations
		}

		originEvidence, probeErr := probeStdlibOriginEvidence(ctx, tmpDir, fromTC, toTC, fromCopy, toCopy, modules, diffRep)
		declComp := ClassifyDeclDiffWithOrigin(diffRep, beforeSnap, afterSnap, originEvidence)

		var details []string
		if probeErr != nil {
			msg := fmt.Sprintf("stdlib origin verification failed (failing closed): %v", probeErr)
			details = append(details, msg)
			limitations = append(limitations, msg)
		}
		for _, reg := range declComp.Regressions {
			cats := make([]string, len(reg.Categories))
			for i, c := range reg.Categories {
				cats[i] = string(c)
			}
			line := fmt.Sprintf("REGRESSION %s:%s [%s]", reg.Module, reg.Name, strings.Join(cats, ", "))
			if len(reg.Details) > 0 {
				line += ": " + strings.Join(reg.Details, "; ")
			}
			details = append(details, line)
		}
		for _, inc := range declComp.IncompleteCoverage {
			target := "report"
			if inc.Module != "" || inc.Name != "" {
				target = inc.Module + ":" + inc.Name
			}
			details = append(details, fmt.Sprintf("INCOMPLETE %s: %s", target, inc.Reason))
		}
		for _, ch := range declComp.StdlibExternChurn {
			var parts []string
			if len(ch.AddedDeps) > 0 {
				parts = append(parts, "added=["+strings.Join(ch.AddedDeps, ", ")+"]")
			}
			if len(ch.RemovedDeps) > 0 {
				parts = append(parts, "removed=["+strings.Join(ch.RemovedDeps, ", ")+"]")
			}
			delta := strings.Join(parts, " ")
			if delta == "" {
				delta = strings.Join(ch.TrustChanges, "; ")
			}
			details = append(details, fmt.Sprintf("stdlib externDeps churn %s:%s: %s", ch.Module, ch.Name, delta))
		}
		for _, disc := range declComp.Disclosures {
			details = append(details, "disclosure: "+disc)
		}
		for _, note := range declComp.NonRegressionChanges {
			details = append(details, note)
		}
		if len(declComp.BuildSHA256ChangedMod) > 0 {
			details = append(details, "buildSHA256 changed in module(s): "+strings.Join(declComp.BuildSHA256ChangedMod, ", "))
		}

		summary := fmt.Sprintf("compared %d declaration(s): regressions=%d incomplete=%d stdlib_extern_churn=%d excluded_stdlib=%d",
			diffRep.Summary.ComparedCount, len(declComp.Regressions), len(declComp.IncompleteCoverage),
			len(declComp.StdlibExternChurn), len(declComp.ExcludedStdlibCoverage))
		p5.Checks = append(p5.Checks, Check{
			Name:    "leandiff_compare",
			Status:  declComp.Status,
			Summary: summary,
			Details: details,
		})
		if len(declComp.Disclosures) > 0 {
			disclosures = append(disclosures, declComp.Disclosures...)
			limitations = append(limitations, declComp.Disclosures...)
		}
		if len(declComp.IncompleteCoverage) > 0 {
			limitations = append(limitations, fmt.Sprintf("leandiff coverage incomplete (%d gap(s); missing evidence or unresolved non-stdlib/unattributed dependencies)", len(declComp.IncompleteCoverage)))
		}
		p5.Status = declComp.Status
		p5.Summary = summary
		return p4, comp, p5, &declComp, samplePrereq, disclosures, skips, limitations
	}

	p5Status := StatusSkipped
	p5Msg := "declaration diff skipped because one or both sample builds did not succeed"
	if !prof.From.Installed || !prof.To.Installed {
		p5Status = StatusMissingPrerequisite
		p5Msg = "declaration diff skipped because one or both local toolchains are unavailable"
	}
	p5.Checks = append(p5.Checks, Check{
		Name:    "leandiff_compare",
		Status:  p5Status,
		Summary: p5Msg,
	})
	p5.Status = p5Status
	p5.Summary = p5Msg
	return p4, comp, p5, nil, samplePrereq, disclosures, skips, limitations
}

type sampleSideRun struct {
	result        SampleSideResult
	checks        []Check
	skips         []string
	envSummaries  map[string][]environment.Summary
	compilerDescs map[string]*compiler.Description
	vetReport     *vet.Report
}

func runSampleSide(
	ctx context.Context,
	role, srcRoot, dstRoot, lakeDir string,
	modules []string,
	side ToolchainSide,
	tc *toolchain.Toolchain,
) sampleSideRun {
	out := sampleSideRun{
		result: SampleSideResult{
			Label:            side.Label,
			BuildSHA256ByMod: map[string]string{},
		},
	}

	if !side.Installed || tc == nil {
		out.checks = append(out.checks, Check{
			Name:    role + "_sample",
			Status:  StatusMissingPrerequisite,
			Summary: fmt.Sprintf("sample checks skipped for %s: toolchain %s unavailable", role, side.Label),
		})
		return out
	}

	if err := CopySampleTree(srcRoot, dstRoot, lakeDir, side.Label); err != nil {
		out.result.Error = err.Error()
		out.checks = append(out.checks, Check{
			Name:    role + "_sample_copy",
			Status:  StatusFailed,
			Summary: fmt.Sprintf("copy sample for %s failed: %v", side.Label, err),
		})
		return out
	}

	dstDir := filepath.Join(dstRoot, lakeDir)

	// 1. lake.Check
	if err := lake.Check(ctx, *tc, dstDir); err != nil {
		out.result.Error = err.Error()
		out.checks = append(out.checks, Check{
			Name:    role + "_lake_check",
			Status:  StatusFailed,
			Summary: fmt.Sprintf("%s lake.Check failed: %v", side.Label, err),
		})
		return out
	}
	out.result.LakeChecked = true
	out.checks = append(out.checks, Check{
		Name:    role + "_lake_check",
		Status:  StatusPassed,
		Summary: fmt.Sprintf("%s lake revision matched (%s)", side.Label, shortSHA(tc.Profile.Revision)),
	})

	// 2. Core lean --stdin elaboration
	elabCmd := tc.Command(ctx, "lean", "--stdin")
	elabCmd.Dir = dstDir
	elabCmd.Stdin = strings.NewReader("example : True := by trivial\n")
	if elabOut, err := elabCmd.CombinedOutput(); err != nil {
		out.result.Error = fmt.Sprintf("core elaboration failed: %v", err)
		out.checks = append(out.checks, Check{
			Name:    role + "_core_elaboration",
			Status:  StatusFailed,
			Summary: fmt.Sprintf("%s lean --stdin elaboration failed: %v", side.Label, err),
			Details: splitCompactLines(elabOut),
		})
		return out
	}
	out.result.CoreElaborated = true
	out.checks = append(out.checks, Check{
		Name:    role + "_core_elaboration",
		Status:  StatusPassed,
		Summary: fmt.Sprintf("%s core lean --stdin elaboration succeeded", side.Label),
	})

	// 3. lake.Build
	buildRes, err := lake.Build(ctx, *tc, dstDir, lake.BuildOptions{}, modules...)
	if err != nil {
		out.result.Error = err.Error()
		var details []string
		if buildRes != nil {
			details = append(details, splitCompactLines([]byte(buildRes.Stderr))...)
			details = append(details, splitCompactLines([]byte(buildRes.Stdout))...)
		}
		out.checks = append(out.checks, Check{
			Name:    role + "_lake_build",
			Status:  StatusFailed,
			Summary: fmt.Sprintf("%s lake build %s failed: %v", side.Label, strings.Join(modules, " "), err),
			Details: details,
		})
		return out
	}
	out.result.BuildPassed = true
	out.checks = append(out.checks, Check{
		Name:    role + "_lake_build",
		Status:  StatusPassed,
		Summary: fmt.Sprintf("%s lake build succeeded (%s)", side.Label, strings.Join(modules, ", ")),
	})

	// 4. environment.OpenSession (List + Summarize)
	sess, err := environment.OpenSession(ctx, *tc, dstDir)
	if err != nil {
		out.result.Error = err.Error()
		out.checks = append(out.checks, Check{
			Name:    role + "_environment",
			Status:  StatusFailed,
			Summary: fmt.Sprintf("%s environment.OpenSession failed: %v", side.Label, err),
		})
	} else {
		defer sess.Close()
		summaries := make(map[string][]environment.Summary, len(modules))
		var envErr error
		totalDecls := 0
		for _, mod := range modules {
			names, err := sess.List(ctx, mod)
			if err != nil {
				envErr = fmt.Errorf("list %s: %w", mod, err)
				break
			}
			totalDecls += len(names)
			if len(names) == 0 {
				summaries[mod] = nil
				continue
			}
			rows, err := sess.Summarize(ctx, mod, names...)
			if err != nil {
				envErr = fmt.Errorf("summarize %s: %w", mod, err)
				break
			}
			summaries[mod] = rows
			if len(rows) > 0 && rows[0].Provenance.BuildSHA256 != "" {
				out.result.BuildSHA256ByMod[mod] = rows[0].Provenance.BuildSHA256
			}
		}
		if envErr != nil {
			out.result.Error = envErr.Error()
			out.checks = append(out.checks, Check{
				Name:    role + "_environment",
				Status:  StatusFailed,
				Summary: fmt.Sprintf("%s environment query failed: %v", side.Label, envErr),
			})
		} else {
			out.envSummaries = summaries
			out.result.DeclCount = totalDecls
			out.checks = append(out.checks, Check{
				Name:    role + "_environment",
				Status:  StatusPassed,
				Summary: fmt.Sprintf("%s environment session listed and summarized %d declaration(s)", side.Label, totalDecls),
			})
		}
	}

	// 5. compiler.Inspect (+ bind.Generate on matching checked-in release)
	descs := make(map[string]*compiler.Description, len(modules))
	records := make(map[string]*compiler.Record, len(modules))
	var compErr error
	totalExports := 0
	for _, mod := range modules {
		rec, err := compiler.Inspect(ctx, *tc, dstDir, mod)
		if err != nil {
			compErr = fmt.Errorf("inspect %s: %w", mod, err)
			break
		}
		desc, err := rec.Decode()
		if err != nil {
			compErr = fmt.Errorf("decode %s: %w", mod, err)
			break
		}
		records[mod] = rec
		descs[mod] = desc
		for _, e := range desc.Exports {
			if e.Module == desc.Root {
				totalExports++
			}
		}
	}
	if compErr != nil {
		out.result.Error = compErr.Error()
		out.checks = append(out.checks, Check{
			Name:    role + "_compiler_inspect",
			Status:  StatusFailed,
			Summary: fmt.Sprintf("%s compiler.Inspect failed: %v", side.Label, compErr),
		})
	} else {
		out.compilerDescs = descs
		out.result.ExportCount = totalExports
		out.checks = append(out.checks, Check{
			Name:    role + "_compiler_inspect",
			Status:  StatusPassed,
			Summary: fmt.Sprintf("%s compiler.Inspect decoded %d export(s) across %d module(s)", side.Label, totalExports, len(modules)),
		})

		// Run bind.Generate only on the side matching checked-in liblean.HeaderRelease.
		if tc.Profile.Release == liblean.HeaderRelease && tc.Profile.Revision == liblean.HeaderCommit {
			if totalExports == 0 {
				out.result.BindStatus = StatusSkipped
				out.result.BindNote = "sample modules declare no direct @[export] functions"
				out.checks = append(out.checks, Check{
					Name:    role + "_bind_generate",
					Status:  StatusSkipped,
					Summary: fmt.Sprintf("%s bind.Generate skipped: %s", side.Label, out.result.BindNote),
				})
			} else {
				var bindErr error
				boundMods := 0
				for _, mod := range modules {
					desc := descs[mod]
					hasDirect := false
					for _, e := range desc.Exports {
						if e.Module == desc.Root {
							hasDirect = true
							break
						}
					}
					if !hasDirect {
						continue
					}
					if _, err := bind.Generate("rehearsebind", records[mod]); err != nil {
						bindErr = fmt.Errorf("bind %s: %w", mod, err)
						break
					}
					boundMods++
				}
				if bindErr != nil {
					out.result.BindStatus = StatusFailed
					out.result.BindNote = bindErr.Error()
					out.checks = append(out.checks, Check{
						Name:    role + "_bind_generate",
						Status:  StatusFailed,
						Summary: fmt.Sprintf("%s bind.Generate failed: %v", side.Label, bindErr),
					})
				} else {
					out.result.BindStatus = StatusPassed
					out.result.BindNote = fmt.Sprintf("generated Go bindings for %d module(s)", boundMods)
					out.checks = append(out.checks, Check{
						Name:    role + "_bind_generate",
						Status:  StatusPassed,
						Summary: fmt.Sprintf("%s bind.Generate succeeded (%d module(s))", side.Label, boundMods),
					})
				}
			}
		} else {
			out.result.BindStatus = StatusSkipped
			out.result.BindNote = fmt.Sprintf("checked-in liblean pins %s, not %s", liblean.HeaderRelease, tc.Profile.Release)
			msg := fmt.Sprintf("%s bind.Generate skipped: %s", side.Label, out.result.BindNote)
			out.skips = append(out.skips, msg)
			out.checks = append(out.checks, Check{
				Name:    role + "_bind_generate",
				Status:  StatusSkipped,
				Summary: msg,
			})
		}
	}

	// 6. leanvet.Run with explicit Toolchain override.
	vetRep, err := leanvet.Run(ctx, leanvet.Options{
		Root:      dstDir,
		Modules:   modules,
		NoBuild:   true,
		Toolchain: tc,
	})
	if err != nil {
		out.checks = append(out.checks, Check{
			Name:    role + "_leanvet",
			Status:  StatusFailed,
			Summary: fmt.Sprintf("%s leanvet failed: %v", side.Label, err),
		})
	} else {
		out.vetReport = vetRep
		s := SummarizeLeanvet(vetRep)
		out.result.Leanvet = &s
		status := StatusPassed
		if !s.Complete || s.Critical > 0 || s.Error > 0 {
			status = StatusFailed
		}
		out.checks = append(out.checks, Check{
			Name:   role + "_leanvet",
			Status: status,
			Summary: fmt.Sprintf("%s leanvet: complete=%t decls=%d critical=%d error=%d warning=%d info=%d",
				side.Label, s.Complete, s.Declarations, s.Critical, s.Error, s.Warning, s.Info),
			Details: s.Findings,
		})
	}

	return out
}

var reSampleLakeLib = regexp.MustCompile(`^\s*name\s*=\s*"([^"]+)"`)

func discoverSampleModules(root string) []string {
	data, err := os.ReadFile(filepath.Join(root, "lakefile.toml"))
	if err != nil {
		return nil
	}
	var libs []string
	inLib := false
	for _, ln := range strings.Split(string(data), "\n") {
		t := strings.TrimSpace(ln)
		if strings.HasPrefix(t, "[") {
			inLib = t == "[[lean_lib]]"
			continue
		}
		if inLib {
			if m := reSampleLakeLib.FindStringSubmatch(ln); m != nil {
				libs = append(libs, m[1])
				inLib = false
			}
		}
	}
	return sortCompact(libs)
}
