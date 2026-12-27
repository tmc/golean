package rehearse

import (
	"bytes"
	"cmp"
	"context"
	"encoding/json"
	"fmt"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"

	"github.com/tmc/golean/liblean"
	"github.com/tmc/golean/toolchain"
)

// SurfaceParam describes one C parameter in libgen's surface.json.
type SurfaceParam struct {
	Name string `json:"Name,omitempty"`
	Type string `json:"Type"`
}

// SurfaceDecl describes one C function declaration in surface.json.
type SurfaceDecl struct {
	Name       string         `json:"Name"`
	ReturnType string         `json:"ReturnType"`
	Params     []SurfaceParam `json:"Params"`
}

// SurfaceInline records translated, tested, and skipped inline functions.
type SurfaceInline struct {
	Translated []string          `json:"translated"`
	Tested     []string          `json:"tested"`
	Skipped    map[string]string `json:"skipped"`
}

// Surface models libgen's generated liblean/surface.json manifest.
type Surface struct {
	Release      string            `json:"release"`
	Revision     string            `json:"revision"`
	Headers      map[string]string `json:"headers_sha256"`
	Bound        []string          `json:"bound"`
	Skipped      map[string]string `json:"skipped"`
	Declarations []SurfaceDecl     `json:"c_declarations"`
	Inline       SurfaceInline     `json:"inline"`
}

// SurfaceCounts summarizes declaration and inline binding coverage.
type SurfaceCounts struct {
	Declarations     int `json:"declarations"`
	Bound            int `json:"bound"`
	Skipped          int `json:"skipped"`
	InlineTranslated int `json:"inlineTranslated"`
	InlineTested     int `json:"inlineTested"`
	InlineSkipped    int `json:"inlineSkipped"`
	InlineTotal      int `json:"inlineTotal"`
}

// Counts returns exact declaration and inline coverage counts for s.
func (s Surface) Counts() SurfaceCounts {
	return SurfaceCounts{
		Declarations:     len(s.Declarations),
		Bound:            len(s.Bound),
		Skipped:          len(s.Skipped),
		InlineTranslated: len(s.Inline.Translated),
		InlineTested:     len(s.Inline.Tested),
		InlineSkipped:    len(s.Inline.Skipped),
		InlineTotal:      len(s.Inline.Translated) + len(s.Inline.Skipped),
	}
}

// DeclChange records an added, removed, or changed surface declaration.
type DeclChange struct {
	Name   string `json:"name"`
	Before string `json:"before,omitempty"`
	After  string `json:"after,omitempty"`
}

// SurfaceDiff records the structured ABI and inline comparison delta between
// two generated surface.json manifests.
type SurfaceDiff struct {
	FromCounts          SurfaceCounts `json:"fromCounts"`
	ToCounts            SurfaceCounts `json:"toCounts"`
	Added               []DeclChange  `json:"added,omitempty"`
	Removed             []DeclChange  `json:"removed,omitempty"`
	Changed             []DeclChange  `json:"changed,omitempty"`
	RetiredRemoved      []string      `json:"retiredRemoved,omitempty"`
	InlineGained        []string      `json:"inlineGained,omitempty"`
	InlineLost          []string      `json:"inlineLost,omitempty"`
	InlineLostUnretired []string      `json:"inlineLostUnretired,omitempty"`
}

// HasChanges reports whether any declaration or inline comparison changed.
func (d SurfaceDiff) HasChanges() bool {
	return len(d.Added) > 0 || len(d.Removed) > 0 || len(d.Changed) > 0 ||
		len(d.InlineGained) > 0 || len(d.InlineLost) > 0
}

// SurfaceSideResult records binding generation results for one side.
type SurfaceSideResult struct {
	Label            string        `json:"label"`
	Generated        bool          `json:"generated"`
	CheckPassed      bool          `json:"checkPassed"`
	MatchesCheckedIn *bool         `json:"matchesCheckedIn,omitempty"`
	CheckedInDiffs   []string      `json:"checkedInDiffs,omitempty"`
	Counts           SurfaceCounts `json:"counts"`
	Error            string        `json:"error,omitempty"`
}

// SurfaceComparison holds Phase 2 generation results and ABI diff.
type SurfaceComparison struct {
	LibgenDir string            `json:"libgenDir,omitempty"`
	From      SurfaceSideResult `json:"from"`
	To        SurfaceSideResult `json:"to"`
	Diff      *SurfaceDiff      `json:"diff,omitempty"`
}

type surfaceArtifacts struct {
	fromDir     string
	toDir       string
	fromSurface *Surface
	toSurface   *Surface
	libgenReady bool
}

// ParseSurface decodes and validates a libgen surface.json payload.
func ParseSurface(data []byte) (Surface, error) {
	var s Surface
	if err := json.Unmarshal(data, &s); err != nil {
		return s, fmt.Errorf("parse surface.json: %w", err)
	}
	if len(s.Declarations) == 0 {
		return s, fmt.Errorf("parse surface.json: no c_declarations")
	}
	if len(s.Inline.Tested) == 0 {
		return s, fmt.Errorf("parse surface.json: no inline tested comparisons")
	}
	return s, nil
}

// ReadSurfaceFile reads and parses a surface.json file from disk.
func ReadSurfaceFile(path string) (Surface, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return Surface{}, fmt.Errorf("read %s: %w", path, err)
	}
	s, err := ParseSurface(data)
	if err != nil {
		return Surface{}, fmt.Errorf("%s: %w", path, err)
	}
	return s, nil
}

func surfaceDeclMap(s Surface) map[string]string {
	m := make(map[string]string, len(s.Declarations)+len(s.Inline.Translated)+len(s.Inline.Skipped))
	boundSet := make(map[string]struct{}, len(s.Bound))
	for _, b := range s.Bound {
		boundSet[b] = struct{}{}
	}
	for _, d := range s.Declarations {
		types := make([]string, len(d.Params))
		for i, p := range d.Params {
			types[i] = p.Type
		}
		_, isBound := boundSet[d.Name]
		m[d.Name] = fmt.Sprintf("%s(%s) bound=%t", d.ReturnType, strings.Join(types, ", "), isBound)
	}
	for _, name := range s.Inline.Translated {
		m[name] = "inline"
	}
	for name, why := range s.Inline.Skipped {
		m[name] = "inline skipped: " + why
	}
	return m
}

// DiffSurfaces computes the deterministic declaration and inline C comparison
// diff from before to after. Any removed symbol or lost inline comparison listed
// in toRetire is tracked as explicitly retired.
func DiffSurfaces(from, to Surface, toRetire []string) SurfaceDiff {
	oldMap := surfaceDeclMap(from)
	newMap := surfaceDeclMap(to)

	retireSet := make(map[string]struct{}, len(toRetire))
	for _, name := range toRetire {
		retireSet[name] = struct{}{}
	}

	d := SurfaceDiff{
		FromCounts: from.Counts(),
		ToCounts:   to.Counts(),
	}

	for name, beforeSig := range oldMap {
		afterSig, ok := newMap[name]
		if !ok {
			d.Removed = append(d.Removed, DeclChange{Name: name, Before: beforeSig})
			if _, retired := retireSet[name]; retired {
				d.RetiredRemoved = append(d.RetiredRemoved, name)
			}
		} else if beforeSig != afterSig {
			d.Changed = append(d.Changed, DeclChange{Name: name, Before: beforeSig, After: afterSig})
		}
	}
	for name, afterSig := range newMap {
		if _, ok := oldMap[name]; !ok {
			d.Added = append(d.Added, DeclChange{Name: name, After: afterSig})
		}
	}

	cmpDecl := func(a, b DeclChange) int {
		return cmp.Compare(a.Name, b.Name)
	}
	slices.SortFunc(d.Added, cmpDecl)
	slices.SortFunc(d.Removed, cmpDecl)
	slices.SortFunc(d.Changed, cmpDecl)
	d.RetiredRemoved = sortCompact(d.RetiredRemoved)

	d.InlineGained = setDiff(to.Inline.Tested, from.Inline.Tested)
	d.InlineLost = setDiff(from.Inline.Tested, to.Inline.Tested)
	for _, fn := range d.InlineLost {
		if _, retired := retireSet[fn]; !retired {
			d.InlineLostUnretired = append(d.InlineLostUnretired, fn)
		}
	}
	d.InlineLostUnretired = sortCompact(d.InlineLostUnretired)
	return d
}

// CompareGeneratedDir compares generated liblean files (surface.json, *.gen.go,
// *.gen_test.go) byte-for-byte between checkedInDir and generatedDir, returning
// a sorted list of filenames that differ or are missing on either side.
func CompareGeneratedDir(checkedInDir, generatedDir string) ([]string, error) {
	names := map[string]bool{}
	for _, dir := range []string{checkedInDir, generatedDir} {
		entries, err := os.ReadDir(dir)
		if err != nil {
			return nil, fmt.Errorf("read directory %s: %w", dir, err)
		}
		for _, e := range entries {
			name := e.Name()
			if name == "surface.json" || strings.HasSuffix(name, ".gen.go") || strings.HasSuffix(name, ".gen_test.go") {
				names[name] = true
			}
		}
	}
	var diffs []string
	for _, name := range slices.Sorted(maps.Keys(names)) {
		x, errX := os.ReadFile(filepath.Join(checkedInDir, name))
		y, errY := os.ReadFile(filepath.Join(generatedDir, name))
		if errX != nil || errY != nil || !bytes.Equal(x, y) {
			diffs = append(diffs, name)
		}
	}
	return diffs, nil
}

// ValidateLibgenDir verifies that dir is an explicit libgen checkout containing
// cmd/gen-lean with -profile flag support. It performs only read-only checks.
func ValidateLibgenDir(dir string) error {
	if strings.TrimSpace(dir) == "" {
		return fmt.Errorf("no -libgen checkout path specified (never auto-guessed)")
	}
	info, err := os.Stat(dir)
	if err != nil {
		return fmt.Errorf("stat libgen dir %s: %w", dir, err)
	}
	if !info.IsDir() {
		return fmt.Errorf("libgen path %s is not a directory", dir)
	}
	if _, err := os.Stat(filepath.Join(dir, "go.mod")); err != nil {
		return fmt.Errorf("libgen dir %s is missing go.mod: %w", dir, err)
	}
	genDir := filepath.Join(dir, "cmd", "gen-lean")
	entries, err := os.ReadDir(genDir)
	if err != nil {
		return fmt.Errorf("libgen dir %s is missing cmd/gen-lean: %w", dir, err)
	}
	supportsProfile := false
	for _, e := range entries {
		if e.IsDir() || !strings.HasSuffix(e.Name(), ".go") || strings.HasSuffix(e.Name(), "_test.go") {
			continue
		}
		data, err := os.ReadFile(filepath.Join(genDir, e.Name()))
		if err != nil {
			return fmt.Errorf("read %s: %w", filepath.Join(genDir, e.Name()), err)
		}
		if bytes.Contains(data, []byte(`"profile"`)) {
			supportsProfile = true
			break
		}
	}
	if !supportsProfile {
		return fmt.Errorf("libgen cmd/gen-lean in %s does not declare -profile support", dir)
	}
	return nil
}

func runSurfacePhase(
	ctx context.Context,
	repoRoot, tmpDir string,
	opts Options,
	prof *ProfileComparison,
	fromTC, toTC *toolchain.Toolchain,
) (PhaseReport, *SurfaceComparison, *surfaceArtifacts, Check, []string, []string) {
	phase := PhaseReport{
		ID:   "bindings_surface",
		Name: "Binding Regeneration & ABI Surface Diff",
	}
	comp := &SurfaceComparison{
		LibgenDir: opts.LibgenDir,
		From:      SurfaceSideResult{Label: opts.From},
		To:        SurfaceSideResult{Label: opts.To},
	}
	art := &surfaceArtifacts{}
	var skips, limitations []string

	if err := ValidateLibgenDir(opts.LibgenDir); err != nil {
		prereq := Check{
			Name:    "libgen",
			Status:  StatusMissingPrerequisite,
			Summary: fmt.Sprintf("libgen prerequisite missing: %v", err),
		}
		phase.Checks = append(phase.Checks, prereq)
		phase.Status = StatusMissingPrerequisite
		phase.Summary = "binding regeneration skipped: valid -libgen checkout required"
		return phase, comp, art, prereq, skips, limitations
	}
	absLibgen, err := filepath.Abs(opts.LibgenDir)
	if err == nil {
		comp.LibgenDir = absLibgen
	} else {
		absLibgen = opts.LibgenDir
	}

	if _, err := exec.LookPath("clang"); err != nil {
		prereq := Check{
			Name:    "clang",
			Status:  StatusMissingPrerequisite,
			Summary: "host clang not found in PATH (required by gen-lean to parse lean.h)",
		}
		phase.Checks = append(phase.Checks, prereq)
		phase.Status = StatusMissingPrerequisite
		phase.Summary = "binding regeneration skipped: host clang missing"
		return phase, comp, art, prereq, skips, limitations
	}

	art.libgenReady = true
	prereq := Check{
		Name:    "libgen",
		Status:  StatusPassed,
		Summary: fmt.Sprintf("validated libgen checkout at %s (cmd/gen-lean -profile)", absLibgen),
	}

	// Generate & check both sides in isolated scratch directories.
	fromDir := filepath.Join(tmpDir, "gen-from", "liblean")
	toDir := filepath.Join(tmpDir, "gen-to", "liblean")

	fromRes, fromSurf, fromChecks, fromSkip := generateSurfaceSide(ctx, repoRoot, absLibgen, tmpDir, "from", prof.From, fromTC, fromDir)
	comp.From = fromRes
	art.fromDir = fromDir
	art.fromSurface = fromSurf
	phase.Checks = append(phase.Checks, fromChecks...)
	if fromSkip != "" {
		skips = append(skips, fromSkip)
	}

	toRes, toSurf, toChecks, toSkip := generateSurfaceSide(ctx, repoRoot, absLibgen, tmpDir, "to", prof.To, toTC, toDir)
	comp.To = toRes
	art.toDir = toDir
	art.toSurface = toSurf
	phase.Checks = append(phase.Checks, toChecks...)
	if toSkip != "" {
		skips = append(skips, toSkip)
	}

	if fromSurf != nil && toSurf != nil {
		diff := DiffSurfaces(*fromSurf, *toSurf, toTC.Profile.Retire)
		comp.Diff = &diff

		var details []string
		details = append(details, fmt.Sprintf("bound: %d -> %d, skipped: %d -> %d",
			diff.FromCounts.Bound, diff.ToCounts.Bound, diff.FromCounts.Skipped, diff.ToCounts.Skipped))
		details = append(details, fmt.Sprintf("inline translated: %d/%d -> %d/%d, inline tested: %d -> %d",
			diff.FromCounts.InlineTranslated, diff.FromCounts.InlineTotal,
			diff.ToCounts.InlineTranslated, diff.ToCounts.InlineTotal,
			diff.FromCounts.InlineTested, diff.ToCounts.InlineTested))
		for _, a := range diff.Added {
			details = append(details, "+ "+a.Name+" "+a.After)
		}
		for _, r := range diff.Removed {
			tag := ""
			if slices.Contains(diff.RetiredRemoved, r.Name) {
				tag = " (retired)"
			}
			details = append(details, "- "+r.Name+" "+r.Before+tag)
		}
		for _, c := range diff.Changed {
			details = append(details, "~ "+c.Name+" "+c.Before+" -> "+c.After)
		}
		if len(diff.InlineGained) > 0 {
			details = append(details, "inline gained: "+strings.Join(diff.InlineGained, ", "))
		}
		if len(diff.InlineLost) > 0 {
			details = append(details, "inline lost: "+strings.Join(diff.InlineLost, ", "))
		}
		if len(diff.InlineLostUnretired) > 0 {
			details = append(details, "unretired lost inline comparisons: "+strings.Join(diff.InlineLostUnretired, ", "))
		}

		status := StatusPassed
		summary := fmt.Sprintf("surface ABI identical (%d bound, %d inline tested)", diff.ToCounts.Bound, diff.ToCounts.InlineTested)
		if len(diff.InlineLostUnretired) > 0 {
			status = StatusFailed
			summary = fmt.Sprintf("lost %d inline C comparison(s) without retirement: %s",
				len(diff.InlineLostUnretired), strings.Join(diff.InlineLostUnretired, ", "))
		} else if diff.HasChanges() {
			status = StatusExpectedChange
			summary = fmt.Sprintf("ABI surface delta: +%d/-%d/~%d decls, bound %d->%d, inline tested %d->%d (+%d/-%d)",
				len(diff.Added), len(diff.Removed), len(diff.Changed),
				diff.FromCounts.Bound, diff.ToCounts.Bound,
				diff.FromCounts.InlineTested, diff.ToCounts.InlineTested,
				len(diff.InlineGained), len(diff.InlineLost))
		}
		phase.Checks = append(phase.Checks, Check{
			Name:    "surface_abi_diff",
			Status:  status,
			Summary: summary,
			Details: details,
		})
		limitations = append(limitations, "surface.json diff compares C signatures and binding/inline coverage; it does not prove inline body semantic equivalence beyond C comparison tests")
	} else {
		diffStatus := StatusSkipped
		if !prof.From.Installed || !prof.To.Installed {
			diffStatus = StatusMissingPrerequisite
		}
		phase.Checks = append(phase.Checks, Check{
			Name:    "surface_abi_diff",
			Status:  diffStatus,
			Summary: "ABI surface diff skipped because both sides were not generated",
		})
	}

	phase.Status = RollupStatus(phase.Checks)
	if comp.Diff != nil {
		phase.Summary = fmt.Sprintf("bound %d->%d, inline tested %d->%d (+%d/-%d/~%d decls)",
			comp.Diff.FromCounts.Bound, comp.Diff.ToCounts.Bound,
			comp.Diff.FromCounts.InlineTested, comp.Diff.ToCounts.InlineTested,
			len(comp.Diff.Added), len(comp.Diff.Removed), len(comp.Diff.Changed))
	} else {
		phase.Summary = string(phase.Status)
	}
	return phase, comp, art, prereq, skips, limitations
}

func generateSurfaceSide(
	ctx context.Context,
	repoRoot, libgenDir, tmpDir, role string,
	side ToolchainSide,
	tc *toolchain.Toolchain,
	outDir string,
) (SurfaceSideResult, *Surface, []Check, string) {
	res := SurfaceSideResult{Label: side.Label}
	genCheckName := role + "_gen_lean"

	if !side.Installed || tc == nil {
		return res, nil, []Check{{
			Name:    genCheckName,
			Status:  StatusMissingPrerequisite,
			Summary: fmt.Sprintf("cannot regenerate %s bindings: toolchain %s unavailable", role, side.Label),
		}}, ""
	}
	if !side.NativeCapable {
		msg := fmt.Sprintf("binding regeneration skipped for %s (%s is subprocess-only)", role, side.Label)
		return res, nil, []Check{{
			Name:    genCheckName,
			Status:  StatusSkipped,
			Summary: msg,
		}}, msg
	}

	if err := os.MkdirAll(outDir, 0700); err != nil {
		res.Error = err.Error()
		return res, nil, []Check{{
			Name:    genCheckName,
			Status:  StatusFailed,
			Summary: fmt.Sprintf("create output dir for %s: %v", side.Label, err),
		}}, ""
	}
	profBytes, err := json.Marshal(tc.Profile)
	if err != nil {
		res.Error = err.Error()
		return res, nil, []Check{{
			Name:    genCheckName,
			Status:  StatusFailed,
			Summary: fmt.Sprintf("marshal profile for %s: %v", side.Label, err),
		}}, ""
	}
	profFile := filepath.Join(tmpDir, role+"-profile.json")
	if err := os.WriteFile(profFile, profBytes, 0600); err != nil {
		res.Error = err.Error()
		return res, nil, []Check{{
			Name:    genCheckName,
			Status:  StatusFailed,
			Summary: fmt.Sprintf("write temp profile for %s: %v", side.Label, err),
		}}, ""
	}

	baseArgs := []string{
		"run", "-mod=readonly", "./cmd/gen-lean",
		"-include", filepath.Join(tc.Root, "include"),
		"-profile", profFile,
		"-output", outDir,
	}
	if out, err := runGoCommand(ctx, libgenDir, append(os.Environ(), "GOWORK=off"), baseArgs...); err != nil {
		res.Error = fmt.Sprintf("gen-lean failed: %v: %s", err, compactOutput(out))
		return res, nil, []Check{{
			Name:    genCheckName,
			Status:  StatusFailed,
			Summary: fmt.Sprintf("gen-lean failed for %s: %v", side.Label, err),
			Details: splitCompactLines(out),
		}}, ""
	}
	res.Generated = true

	checkArgs := append(slices.Clone(baseArgs), "-check")
	if out, err := runGoCommand(ctx, libgenDir, append(os.Environ(), "GOWORK=off"), checkArgs...); err != nil {
		res.Error = fmt.Sprintf("gen-lean -check failed: %v: %s", err, compactOutput(out))
		return res, nil, []Check{{
			Name:    genCheckName,
			Status:  StatusFailed,
			Summary: fmt.Sprintf("gen-lean -check failed for %s: %v", side.Label, err),
			Details: splitCompactLines(out),
		}}, ""
	}
	res.CheckPassed = true

	surf, err := ReadSurfaceFile(filepath.Join(outDir, "surface.json"))
	if err != nil {
		res.Error = err.Error()
		return res, nil, []Check{{
			Name:    genCheckName,
			Status:  StatusFailed,
			Summary: fmt.Sprintf("read generated surface.json for %s: %v", side.Label, err),
		}}, ""
	}
	if surf.Release != tc.Profile.Release || surf.Revision != tc.Profile.Revision || !maps.Equal(surf.Headers, tc.Profile.Headers) {
		res.Error = fmt.Sprintf("generated surface.json disagrees with %s profile", tc.Profile.Release)
		return res, nil, []Check{{
			Name:    genCheckName,
			Status:  StatusFailed,
			Summary: res.Error,
		}}, ""
	}
	res.Counts = surf.Counts()

	checks := []Check{{
		Name:   genCheckName,
		Status: StatusPassed,
		Summary: fmt.Sprintf("%s gen-lean + -check passed: %d bound, %d skipped, %d/%d inline translated, %d tested",
			side.Label, res.Counts.Bound, res.Counts.Skipped, res.Counts.InlineTranslated, res.Counts.InlineTotal, res.Counts.InlineTested),
	}}

	// Byte-for-byte reproducibility check when this side matches checked-in liblean/.
	if tc.Profile.Release == liblean.HeaderRelease && tc.Profile.Platform == runtime.GOOS+"-"+runtime.GOARCH {
		diffs, err := CompareGeneratedDir(filepath.Join(repoRoot, "liblean"), outDir)
		reproName := role + "_checked_in_reproducibility"
		if err != nil {
			res.Error = err.Error()
			checks = append(checks, Check{
				Name:    reproName,
				Status:  StatusFailed,
				Summary: fmt.Sprintf("compare regenerated %s against checked-in liblean/: %v", side.Label, err),
			})
		} else {
			matched := len(diffs) == 0
			res.MatchesCheckedIn = &matched
			res.CheckedInDiffs = diffs
			if matched {
				checks = append(checks, Check{
					Name:    reproName,
					Status:  StatusPassed,
					Summary: fmt.Sprintf("regenerated %s files are byte-for-byte identical to checked-in liblean/", side.Label),
				})
			} else {
				checks = append(checks, Check{
					Name:    reproName,
					Status:  StatusFailed,
					Summary: fmt.Sprintf("regenerated %s differs from checked-in liblean/ (%d file(s))", side.Label, len(diffs)),
					Details: diffs,
				})
			}
		}
	}

	return res, &surf, checks, ""
}

func runGoCommand(ctx context.Context, dir string, env []string, args ...string) ([]byte, error) {
	cmd := exec.CommandContext(ctx, "go", args...)
	cmd.Dir = dir
	cmd.Env = env
	return cmd.CombinedOutput()
}

func compactOutput(b []byte) string {
	s := strings.TrimSpace(string(b))
	if len(s) > 600 {
		return s[:600] + "..."
	}
	return s
}

func splitCompactLines(b []byte) []string {
	var out []string
	for _, ln := range strings.Split(strings.TrimSpace(string(b)), "\n") {
		ln = strings.TrimSpace(ln)
		if ln != "" {
			out = append(out, ln)
		}
		if len(out) >= 12 {
			break
		}
	}
	return out
}
