package leanvet

import (
	"context"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"sort"
	"strconv"
	"strings"

	"github.com/tmc/golean/environment"
	"github.com/tmc/golean/exp/internal/axioms"
	"github.com/tmc/golean/exp/internal/leanlex"
	"github.com/tmc/golean/exp/internal/vet"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

// Options configures a [Run] of leanvet over a Lean 4 Lake workspace.
type Options struct {
	// Root is the Lean workspace directory (or a subdirectory of .lean files).
	Root string
	// Modules lists compiled Lean module names to inspect via golean/environment.
	// When empty and Fast is false, leanvet auto-discovers every [[lean_lib]]
	// declared in lakefile.toml (plus submodules under each library directory).
	// If no modules can be discovered and Fast is false, Run returns an error.
	Modules []string
	// ExcludeModules lists module names intentionally omitted from full-mode
	// inspection so they do not emit uninspected-module warnings.
	ExcludeModules []string
	// Policy controls which transitive axioms are permitted during environment
	// inspection. Zero value defaults to [axioms.CoreAxiomPolicy].
	Policy *axioms.AxiomPolicy
	// Fast selects source-only preview mode (mode="fast-preview") and skips
	// lake build and golean/environment .olean inspection.
	Fast bool
	// NoBuild skips running `lake build` before full-mode environment inspection
	// and instead verifies that existing .olean files are at least as new as
	// their .lean sources, returning an error if any inspected module is stale.
	NoBuild bool
	// ExcludeDirs lists directory basenames to skip (".lake" and ".git" are always skipped).
	ExcludeDirs []string
	// Toolchain optionally overrides [toolchain.Subprocess] when running
	// compiled environment inspection (for example, to rehearse an unembedded
	// local toolchain candidate).
	Toolchain *toolchain.Toolchain
}

type leanFile struct {
	mod     string
	rel     string
	abs     string
	raw     string
	cleaned string // comments, string literals, and char literals replaced with spaces
	lines   []string
	cleanLn []string
}

// Run executes leanvet analyzers against opts.Root and returns a finalized report.
func Run(ctx context.Context, opts Options) (*vet.Report, error) {
	if opts.Root == "" {
		return nil, fmt.Errorf("leanvet: empty root directory")
	}
	absRoot, err := filepath.Abs(opts.Root)
	if err != nil {
		return nil, fmt.Errorf("leanvet: abs root: %w", err)
	}
	absRoot, err = filepath.EvalSymlinks(absRoot)
	if err != nil {
		return nil, fmt.Errorf("resolve lean root: %w", err)
	}
	if opts.Fast && (len(opts.Modules) > 0 || opts.NoBuild || len(opts.ExcludeModules) > 0 || opts.Policy != nil) {
		return nil, fmt.Errorf("leanvet: modules require environment inspection")
	}
	info, err := os.Stat(absRoot)
	if err != nil {
		return nil, fmt.Errorf("leanvet: stat root: %w", err)
	}
	if !info.IsDir() {
		return nil, fmt.Errorf("leanvet: root %s is not a directory", absRoot)
	}

	files, err := loadLeanFiles(ctx, absRoot, opts.ExcludeDirs)
	if err != nil {
		return nil, err
	}
	if len(files) == 0 {
		return nil, fmt.Errorf("leanvet: examined 0 .lean files under %s", absRoot)
	}

	if !opts.Fast {
		if len(opts.Modules) == 0 {
			opts.Modules = discoverLakeLibModules(absRoot, files)
			opts.Modules = slices.DeleteFunc(opts.Modules, func(m string) bool { return slices.Contains(opts.ExcludeModules, m) })
		}
		if len(opts.Modules) == 0 {
			return nil, fmt.Errorf("no modules discovered, specify -mod or use -fast")
		}
		for _, m := range opts.Modules {
			if m == "" || strings.HasPrefix(m, "-") || strings.ContainsAny(m, "/\\:") || strings.Contains(m, "..") || slices.Contains(opts.ExcludeModules, m) {
				return nil, fmt.Errorf("invalid or excluded module %q", m)
			}
		}
	}
	mode := "full"
	if opts.Fast {
		mode = "fast-preview"
	}

	examined := vet.Examined{
		LeanFiles:    len(files),
		Declarations: countSourceDeclarations(files),
	}

	analyzers := []vet.Analyzer{
		vet.Func{Rule: "sorry-source", Fn: func(ctx context.Context, _ vet.Target) ([]vet.Diagnostic, error) {
			return checkSorrySource(files), nil
		}},
		vet.Func{Rule: "custom-axiom-source", Fn: func(ctx context.Context, _ vet.Target) ([]vet.Diagnostic, error) {
			return checkCustomAxiomSource(files), nil
		}},
		vet.Func{Rule: "vacuous-theorem", Fn: func(ctx context.Context, _ vet.Target) ([]vet.Diagnostic, error) {
			return checkVacuousTheoremSource(files), nil
		}},
		vet.Func{Rule: "orphan-checked", Fn: func(ctx context.Context, _ vet.Target) ([]vet.Diagnostic, error) {
			return checkOrphanCheckedSource(files), nil
		}},
	}

	if !opts.Fast {
		policy := axioms.CoreAxiomPolicy()
		if opts.Policy != nil {
			policy = *opts.Policy
		}
		analyzers = append(analyzers, vet.Func{
			Rule: "env-audit",
			Fn: func(ctx context.Context, _ vet.Target) ([]vet.Diagnostic, error) {
				return checkEnvironment(ctx, absRoot, opts.Modules, policy, &examined, files, opts.NoBuild, opts.Toolchain)
			},
		})
	}

	if mode == "full" {
		// For the selected modules use elaborated declarations rather than source guesses.
		analyzers = slices.DeleteFunc(analyzers, func(a vet.Analyzer) bool { return a.Name() == "orphan-checked" || a.Name() == "vacuous-theorem" })
	}
	rep, err := vet.Run(ctx, "leanvet", mode, vet.Target{LeanRoot: absRoot, Fast: opts.Fast}, analyzers...)
	if err != nil {
		return nil, err
	}
	for _, f := range files {
		rep.Coverage.Files = append(rep.Coverage.Files, f.abs)
	}
	if mode == "full" {
		rep.Coverage.Modules = append(rep.Coverage.Modules, opts.Modules...)
		rep.Coverage.Executed = append(rep.Coverage.Executed, "axioms", "unsafe-extern", "orphan-checked", "vacuous-theorem")
	} else {
		rep.Coverage.Skipped = append(rep.Coverage.Skipped, "env-audit", "axioms", "unsafe-extern")
		if len(files) == 0 {
			rep.Coverage.Limitations = append(rep.Coverage.Limitations, "no Lean sources")
		}
	}
	rep.Examined = examined
	if !opts.Fast {
		for _, f := range files {
			if f.mod == "lakefile" || slices.Contains(opts.Modules, f.mod) || slices.Contains(opts.ExcludeModules, f.mod) {
				continue
			}
			rep.Coverage.Limitations = append(rep.Coverage.Limitations, "uninspected module "+f.mod)
			rep.Diagnostics = append(rep.Diagnostics, vet.Diagnostic{Rule: "uninspected-module", File: f.rel, Severity: vet.SeverityWarning, Symbol: f.mod, Message: "module omitted from compiled inspection"})
		}
	}
	if !opts.Fast {
		for i, d := range rep.Diagnostics {
			if d.Rule == "sorry-source" || d.Rule == "custom-axiom-source" {
				rep.Diagnostics[i].Severity = vet.SeverityInfo
			}
		}
	}
	rep.Finalize()
	return rep, nil
}

func loadLeanFiles(ctx context.Context, root string, extraSkip []string) ([]leanFile, error) {
	skip := map[string]bool{
		".lake": true,
		".git":  true,
	}
	for _, d := range extraSkip {
		skip[d] = true
	}
	var out []leanFile
	err := filepath.WalkDir(root, func(path string, d fs.DirEntry, walkErr error) error {
		if err := ctx.Err(); err != nil {
			return err
		}
		if walkErr != nil {
			return walkErr
		}
		if d.IsDir() {
			if path != root && skip[d.Name()] {
				return filepath.SkipDir
			}
			return nil
		}
		if filepath.Ext(d.Name()) != ".lean" {
			return nil
		}
		data, err := os.ReadFile(path)
		if err != nil {
			return fmt.Errorf("leanvet: read %s: %w", path, err)
		}
		rel, err := filepath.Rel(root, path)
		if err != nil {
			rel = path
		}
		raw := string(data)
		cleaned := leanlex.Mask(raw, false)
		out = append(out, leanFile{
			rel: filepath.ToSlash(rel),
			abs: path, mod: strings.ReplaceAll(strings.TrimSuffix(filepath.ToSlash(rel), ".lean"), "/", "."),
			raw:     raw,
			cleaned: cleaned,
			lines:   strings.Split(raw, "\n"),
			cleanLn: strings.Split(cleaned, "\n"),
		})
		return nil
	})
	if err != nil {
		return nil, err
	}
	sort.Slice(out, func(i, j int) bool { return out[i].rel < out[j].rel })
	return out, nil
}

var (
	reAdmit       = regexp.MustCompile(`(?:^|\bby\s+|[;·>|]\s*)(admit|stop)(?:\s*$|\s*[;,)])`)
	reSorryTok    = regexp.MustCompile(`(^|[^\p{L}\p{N}\p{M}_'.\x60])(sorry|sorryAx)([^\p{L}\p{N}\p{M}_']|$)`)
	reAxiomDecl   = regexp.MustCompile(`^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable)\s+)*axiom\s+([\p{L}\p{N}\p{M}_'.]+)`)
	reThmHeader   = regexp.MustCompile(`^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable)\s+)*(?:theorem|lemma)\s+([\p{L}\p{N}\p{M}_'.]+)`)
	reDefHeader   = regexp.MustCompile(`^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable)\s+)*(?:def|abbrev|theorem|lemma|inductive|structure|class|instance|example|axiom)\b`)
	reCheckedRet  = regexp.MustCompile(`:\s*([\p{L}\p{N}_]+\.)*Checked\b[^:()]*:=`)
	reTrueGoal    = regexp.MustCompile(`:\s*True\s*:=`)
	reFalseHyp    = regexp.MustCompile(`\(\s*[\p{L}\p{N}\p{M}_']+\s*:\s*False\s*\)`)
	reContraNumEq = regexp.MustCompile(`\(\s*[\p{L}\p{N}\p{M}_']+\s*:\s*(\d+)\s*=\s*(\d+)\s*\)`)
	reContraBool  = regexp.MustCompile(`\(\s*[\p{L}\p{N}\p{M}_']+\s*:\s*(true\s*=\s*false|false\s*=\s*true)\s*\)`)
)

func countSourceDeclarations(files []leanFile) int {
	n := 0
	for _, f := range files {
		for _, ln := range f.cleanLn {
			if reDefHeader.MatchString(ln) {
				n++
			}
		}
	}
	return n
}

func checkSorrySource(files []leanFile) []vet.Diagnostic {
	var ds []vet.Diagnostic
	for _, f := range files {
		for idx, ln := range f.cleanLn {
			token := ""
			if m := reSorryTok.FindStringSubmatch(ln); m != nil {
				token = m[2]
			} else if m := reAdmit.FindStringSubmatch(strings.TrimSpace(ln)); m != nil {
				token = m[1]
			}
			if token != "" {
				ds = append(ds, vet.Diagnostic{
					Rule:     "sorry-source",
					Severity: vet.SeverityWarning,
					File:     f.rel,
					Line:     idx + 1,
					Symbol:   token, Message: "source contains " + token,
					TrustImpact: "check compiled declarations for sorryAx",
				})
			}
		}
	}
	return ds
}

func checkCustomAxiomSource(files []leanFile) []vet.Diagnostic {
	var ds []vet.Diagnostic
	for _, f := range files {
		for idx, ln := range f.cleanLn {
			if m := reAxiomDecl.FindStringSubmatchIndex(ln); m != nil {
				name := f.lines[idx][m[2]:m[3]]
				ds = append(ds, vet.Diagnostic{
					Rule:        "custom-axiom-source",
					Severity:    vet.SeverityWarning,
					File:        f.rel,
					Line:        idx + 1,
					Symbol:      name,
					Message:     fmt.Sprintf("user-declared axiom %s expands trust base", name),
					TrustImpact: "unproved postulate assumed by kernel",
				})
			}
		}
	}
	return ds
}

func checkVacuousTheoremSource(files []leanFile) []vet.Diagnostic {
	var ds []vet.Diagnostic
	for _, f := range files {
		for i := 0; i < len(f.cleanLn); i++ {
			m := reThmHeader.FindStringSubmatch(f.cleanLn[i])
			if m == nil {
				continue
			}
			name := m[1]
			sig := collectDeclHead(f.cleanLn, i, len(f.cleanLn))
			if reTrueGoal.MatchString(sig) {
				ds = append(ds, vet.Diagnostic{
					Rule:        "vacuous-theorem",
					Severity:    vet.SeverityWarning,
					File:        f.rel,
					Line:        i + 1,
					Symbol:      name,
					Message:     fmt.Sprintf("theorem %s concludes trivial True", name),
					TrustImpact: "statement carries no mathematical obligation",
				})
			}
			if reFalseHyp.MatchString(sig) {
				ds = append(ds, vet.Diagnostic{
					Rule:        "vacuous-theorem",
					Severity:    vet.SeverityWarning,
					File:        f.rel,
					Line:        i + 1,
					Symbol:      name,
					Message:     fmt.Sprintf("theorem %s assumes False hypothesis", name),
					TrustImpact: "conclusion holds vacuously for any claim",
				})
			}
			for _, cm := range reContraNumEq.FindAllStringSubmatch(sig, -1) {
				a, err1 := strconv.Atoi(cm[1])
				b, err2 := strconv.Atoi(cm[2])
				if err1 == nil && err2 == nil && a != b {
					ds = append(ds, vet.Diagnostic{
						Rule:        "vacuous-theorem",
						Severity:    vet.SeverityWarning,
						File:        f.rel,
						Line:        i + 1,
						Symbol:      name,
						Message:     fmt.Sprintf("theorem %s assumes contradictory hypothesis %s = %s", name, cm[1], cm[2]),
						TrustImpact: "conclusion holds vacuously from an unsatisfiable premise",
					})
				}
			}
			if bm := reContraBool.FindStringSubmatch(sig); bm != nil {
				ds = append(ds, vet.Diagnostic{
					Rule:        "vacuous-theorem",
					Severity:    vet.SeverityWarning,
					File:        f.rel,
					Line:        i + 1,
					Symbol:      name,
					Message:     fmt.Sprintf("theorem %s assumes contradictory hypothesis %s", name, bm[1]),
					TrustImpact: "conclusion holds vacuously from an unsatisfiable premise",
				})
			}
		}
	}
	return ds
}

// checkOrphanCheckedSource finds pure `Checked ...` source-witness theorems whose
// name is never referenced anywhere across the workspace.
func checkOrphanCheckedSource(files []leanFile) []vet.Diagnostic {
	type checkedThm struct {
		file string
		line int
		name string
	}
	var checked []checkedThm
	uses := make(map[string]bool)
	refs := regexp.MustCompile(`[\p{L}\p{N}_']+`)
	for _, f := range files {

		for i := 0; i < len(f.cleanLn); i++ {
			m := reThmHeader.FindStringSubmatch(f.cleanLn[i])
			if m == nil {
				continue
			}
			head := collectDeclHead(f.cleanLn, i, len(f.cleanLn))
			if !reCheckedRet.MatchString(head) {
				_, proof, ok := strings.Cut(collectDeclBlock(f.cleanLn, i, len(f.cleanLn)), ":=")
				if ok {
					for _, ref := range refs.FindAllString(proof, -1) {
						uses[ref] = true
					}
				}

				continue
			}
			if strings.Contains(head, "∧") || strings.Contains(head, "/\\") {
				continue
			}
			checked = append(checked, checkedThm{
				file: f.rel,
				line: i + 1,
				name: m[1],
			})
		}
	}

	var ds []vet.Diagnostic
	for _, c := range checked {
		name := c.name
		if i := strings.LastIndexByte(name, '.'); i >= 0 {
			name = name[i+1:]
		}
		if !uses[name] {
			ds = append(ds, vet.Diagnostic{
				Rule:        "orphan-checked",
				Severity:    vet.SeverityInfo,
				File:        c.file,
				Line:        c.line,
				Symbol:      c.name,
				Message:     fmt.Sprintf("no source reference to witness %s found in a property proof", c.name),
				Hint:        "connect this Checked witness to a concrete safety/semantic theorem on the lifted program",
				TrustImpact: "confirm consumption with a full module audit",
			})
		}
	}
	return ds
}

func checkEnvironment(ctx context.Context, root string, modules []string, policy axioms.AxiomPolicy, examined *vet.Examined, files []leanFile, noBuild bool, overrideTC *toolchain.Toolchain) ([]vet.Diagnostic, error) {
	projRoot, err := toolchain.Find(root)
	if err != nil {
		return nil, fmt.Errorf("find lean toolchain: %w", err)
	}
	var tc toolchain.Toolchain
	if overrideTC != nil {
		if overrideTC.Root == "" {
			return nil, fmt.Errorf("resolve lean toolchain: empty toolchain root")
		}
		tc = *overrideTC
	} else {
		tc, err = toolchain.Subprocess(ctx, projRoot)
		if err != nil {
			return nil, fmt.Errorf("resolve lean toolchain: %w", err)
		}
	}
	if err := lake.Check(ctx, tc, projRoot); err != nil {
		return nil, err
	}
	if noBuild {
		if err := verifyOleansCurrent(projRoot, files, modules); err != nil {
			return nil, err
		}
	} else {
		args := []string{"build"}
		for _, m := range modules {
			args = append(args, "+"+m)
		}
		if out, err := lake.Command(ctx, tc, projRoot, args...).CombinedOutput(); err != nil {
			return nil, fmt.Errorf("lake build: %w\n%s", err, out)
		}
	}
	sess, err := environment.OpenSession(ctx, tc, projRoot)
	if err != nil {
		return nil, fmt.Errorf("open environment session: %w", err)
	}
	defer sess.Close()

	var ds []vet.Diagnostic
	used := make(map[string]bool)
	var witnesses []environment.Inspection
	examined.Declarations = 0
	for _, mod := range modules {
		rows, err := sess.Inspect(ctx, mod)
		if err != nil {
			return nil, fmt.Errorf("inspect module %s: %w", mod, err)
		}
		if len(rows) == 0 {
			return nil, fmt.Errorf("no declarations in module %s", mod)
		}
		examined.LeanModules++
		examined.Declarations += len(rows)
		for _, r := range rows {
			// Check axioms against policy.
			for _, ax := range policy.Disallowed(r.Axioms) {
				sev := vet.SeverityError
				impact := "disallowed axiom in declaration trust base"
				switch axioms.ClassifyAxiom(ax) {
				case axioms.AxiomSorry:
					sev = vet.SeverityCritical
					impact = "proof relies on sorryAx"
				case axioms.AxiomCompiler:
					impact = "proof trusts Lean compiler / native reduction (e.g. native_decide/bv_decide)"
				}
				ds = append(ds, vet.Diagnostic{
					Rule:        "axioms",
					Severity:    sev,
					File:        r.Module,
					Symbol:      r.Name,
					Message:     fmt.Sprintf("disallowed transitive axiom %s (%s)", ax, axioms.ClassifyAxiom(ax)),
					TrustImpact: impact,
				})
			}

			// Flag unsafe/extern/implementedBy deps on theorems.
			if r.Kind == "theorem" {
				if r.Unsafe || len(r.UnsafeDeps) > 0 {
					ds = append(ds, vet.Diagnostic{
						Rule:        "unsafe-extern",
						Severity:    vet.SeverityError,
						File:        r.Module,
						Symbol:      r.Name,
						Message:     fmt.Sprintf("theorem depends on unsafe definitions (%s)", strings.Join(r.UnsafeDeps, ", ")),
						TrustImpact: "unsafe code bypasses kernel soundness guarantees",
					})
				}
				for attr, deps := range map[string][]string{"extern": r.ExternDeps, "implemented_by": r.ImplementedByDeps} {
					var local []string
					for _, dep := range deps {
						origin := r.DependencyModules[dep]
						// Consult the defining module, never the namespace of the declaration.
						if origin != mod && (strings.HasPrefix(origin, "Init.") || strings.HasPrefix(origin, "Lean.") || strings.HasPrefix(origin, "Std.")) {
							continue
						}
						local = append(local, dep)
					}
					if len(local) > 0 {
						ds = append(ds, vet.Diagnostic{Rule: "unsafe-extern", Severity: vet.SeverityWarning, File: r.Module, Symbol: r.Name, Message: fmt.Sprintf("theorem references @[%s] definitions (%s)", attr, strings.Join(local, ", ")), TrustImpact: "compiled execution can diverge from the logical definition"})
					}
				}
				if r.TrueConclusion || r.FalseHypothesis {
					reason := "conclusion reduces to True"
					if r.FalseHypothesis {
						reason = "hypothesis reduces to False"
					}
					ds = append(ds, vet.Diagnostic{Rule: "vacuous-theorem", Severity: vet.SeverityWarning, File: r.Module, Symbol: r.Name, Message: reason})
				}
				if r.CheckedConclusion {
					witnesses = append(witnesses, r)
				} else if !r.TrueConclusion && !r.FalseHypothesis {
					for _, dep := range r.TransitiveDeps {
						used[dep] = true
					}
				}
			}
		}
	}
	for _, r := range witnesses {
		if !used[r.Name] {
			ds = append(ds, vet.Diagnostic{Rule: "orphan-checked", Severity: vet.SeverityWarning, File: r.Module, Symbol: r.Name, Message: "no inspected property theorem depends on this Checked witness"})
		}
	}
	return ds, nil
}

func collectDeclHead(lines []string, start, maxLines int) string {
	var b strings.Builder
	for i := start; i < len(lines) && i < start+maxLines; i++ {
		if i > start && (reDefHeader.MatchString(lines[i]) || strings.HasPrefix(strings.TrimSpace(lines[i]), "#")) {
			break
		}
		if before, _, ok := strings.Cut(lines[i], ":="); ok {
			b.WriteString(before)
			b.WriteString(":=")
			break
		}
		b.WriteString(lines[i])
		b.WriteByte('\n')
	}
	return b.String()
}

func collectDeclBlock(lines []string, start, maxLines int) string {
	var b strings.Builder
	for i := start; i < len(lines) && i < start+maxLines; i++ {
		if i > start && (reDefHeader.MatchString(lines[i]) || strings.HasPrefix(strings.TrimSpace(lines[i]), "#")) {
			break
		}
		b.WriteString(lines[i])
		b.WriteByte('\n')
	}
	return b.String()
}

var reLakeLibName = regexp.MustCompile(`^\s*name\s*=\s*"([^"]+)"`)

// discoverLakeLibModules parses [[lean_lib]] entries from lakefile.toml and
// returns the sorted list of matching .lean module names in files.
func discoverLakeLibModules(root string, files []leanFile) []string {
	data, err := os.ReadFile(filepath.Join(root, "lakefile.toml"))
	if err != nil {
		return nil
	}
	var libs []string
	inLib := false
	for _, ln := range strings.Split(string(data), "\n") {
		t := strings.TrimSpace(ln)
		if strings.HasPrefix(t, "[[") || strings.HasPrefix(t, "[") {
			inLib = t == "[[lean_lib]]"
			continue
		}
		if inLib {
			if m := reLakeLibName.FindStringSubmatch(ln); m != nil {
				libs = append(libs, m[1])
				inLib = false
			}
		}
	}
	if len(libs) == 0 {
		return nil
	}

	seen := make(map[string]bool)
	var out []string
	for _, lib := range libs {
		matchedAny := false
		for _, f := range files {
			if f.mod == lib || strings.HasPrefix(f.mod, lib+".") {
				matchedAny = true
				if !seen[f.mod] {
					seen[f.mod] = true
					out = append(out, f.mod)
				}
			}
		}
		if !matchedAny && !seen[lib] {
			seen[lib] = true
			out = append(out, lib)
		}
	}
	sort.Strings(out)
	return out
}

// verifyOleansCurrent checks that every inspected module's .olean exists and is
// not older than its corresponding .lean source file.
func verifyOleansCurrent(projRoot string, files []leanFile, modules []string) error {
	fileByMod := make(map[string]leanFile, len(files))
	for _, f := range files {
		fileByMod[f.mod] = f
	}
	for _, mod := range modules {
		oleanPath := filepath.Join(projRoot, ".lake", "build", "lib", "lean", filepath.FromSlash(strings.ReplaceAll(mod, ".", "/"))+".olean")
		oInfo, err := os.Stat(oleanPath)
		if err != nil {
			return fmt.Errorf("stale/missing build for module %s (%s not found); run lake build or omit -no-build", mod, oleanPath)
		}
		if f, ok := fileByMod[mod]; ok {
			sInfo, err := os.Stat(f.abs)
			if err != nil {
				return err
			}
			if sInfo.ModTime().After(oInfo.ModTime()) {
				return fmt.Errorf("stale build: %s is newer than %s; run lake build or omit -no-build", f.rel, oleanPath)
			}
		} else {
			return fmt.Errorf("no source for module %s", mod)
		}
	}
	return nil
}
