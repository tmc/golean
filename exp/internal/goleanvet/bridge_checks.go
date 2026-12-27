package goleanvet

import (
	"fmt"
	"github.com/tmc/golean/exp/internal/leanlex"
	"go/ast"
	"go/token"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"

	"github.com/tmc/golean/exp/internal/vet"
)

var (
	reExportAttr  = regexp.MustCompile(`@\[export\s+([A-Za-z0-9_]+)\]`)
	reWireTagArm  = regexp.MustCompile(`\|\s*"([A-Z])"\s*::`)
	reWireSubkind = regexp.MustCompile(`\|\s*\[\s*[A-Za-z_][A-Za-z0-9_]*\s*,\s*"([a-z0-9_]+)"`)
	reLeanVerdict = regexp.MustCompile(`\\t(MODEL_ACCEPTED|GO_ACCEPTED|FINDING|UNKNOWN|PROVED|COUNTEREXAMPLE)\\t`)
)

type leanBridgeSpec struct {
	file     string
	exports  []string
	tags     map[string]int
	subkinds map[string]int // "subkind" -> line
	verdicts map[string]int
}

// checkWireParity compares Lean @[export] wire bridges against Go encoders,
// Go fallback evaluators (eval*Go), and Go verdict matchers.
func checkWireParity(pkgs []*parsedGoPkg, bridgePaths []string, contracts map[string]BridgeContract, coverage *vet.Coverage) ([]vet.Diagnostic, error) {
	var ds []vet.Diagnostic

	// 1. Go-internal fallback verdict parity (runs even without LeanRoot).
	for _, pkg := range pkgs {
		ds = append(ds, checkGoFallbackVerdictParity(pkg)...)
	}

	if len(bridgePaths) == 0 {
		return ds, nil
	}

	// Collect all string literals emitted in Go encoders / extractors.
	goLiterals := make(map[string]bool)
	goExportRefs := make(map[string]bool)
	tags := map[string]bool{}
	verdicts := map[string]bool{}
	kinds := collectGoExtractedKinds(pkgs)
	for _, pkg := range pkgs {
		for _, f := range pkg.files {
			for _, decl := range f.ast.Decls {
				switch x := decl.(type) {
				case *ast.GenDecl:
					for _, sp := range x.Specs {
						vs, ok := sp.(*ast.ValueSpec)
						if !ok {
							continue
						}
						for i, name := range vs.Names {
							if strings.HasPrefix(name.Name, "Verdict") && i < len(vs.Values) {
								if lit, ok := vs.Values[i].(*ast.BasicLit); ok && lit.Kind == token.STRING {
									verdicts[literal(lit)] = true
								}
							}
						}
					}
				case *ast.FuncDecl:
					if x.Body == nil || !strings.Contains(strings.ToLower(x.Name.Name), "encode") {
						continue
					}
					ast.Inspect(x.Body, func(n ast.Node) bool {
						if lit, ok := n.(*ast.BasicLit); ok && lit.Kind == token.STRING {
							v := literal(lit)
							if len(v) > 0 && v[0] >= 'A' && v[0] <= 'Z' && (len(v) == 1 || v[1] == '|' || v[1] == '\t') {
								tags[v[:1]] = true
							}
						}
						return true
					})
				}
			}
			ast.Inspect(f.ast, func(n ast.Node) bool {
				lit, ok := n.(*ast.BasicLit)
				if !ok || lit.Kind != token.STRING {
					return true
				}
				val := literal(lit)
				goLiterals[val] = true
				for _, exp := range reExportAttr.FindAllStringSubmatch(val, -1) {
					goExportRefs[exp[1]] = true
				}
				return true
			})
		}
	}

	handled := map[string]bool{}
	for _, bp := range bridgePaths {
		spec, err := parseLeanBridgeSpec(bp)
		if err != nil {
			return nil, err
		}
		if contracts != nil {
			ds = append(ds, spec.compare(contracts[bp])...)
		}
		if len(pkgs) == 0 {
			continue
		}
		for tag := range spec.tags {
			handled[tag] = true
		}
		// Check exported symbols are referenced by at least one Go package.
		for _, exp := range spec.exports {
			if !goLiterals[exp] && !goExportRefs[exp] {
				ds = append(ds, vet.Diagnostic{
					Rule:     "wire-parity",
					Severity: vet.SeverityWarning,
					File:     spec.file,
					Symbol:   exp,
					Message:  fmt.Sprintf("Lean @[export %s] is not referenced by any inspected Go package", exp),
					Hint:     "verify the Go purego loader binds this symbol or remove the unused export",
				})
			}
		}

		// Check Lean wire subkinds (e.g. "smem", "vec", "mul32", "cta", "pair", "remote", "slice")
		// have at least one matching Go extractor emission (excluding fallback eval*Go functions).
		for key, line := range spec.tags {
			if !tags[key] {
				ds = append(ds, vet.Diagnostic{Rule: "wire-parity", Severity: vet.SeverityWarning, File: bp, Line: line, Symbol: key, Message: fmt.Sprintf("no inspected Go encoder emits literal tag %q", key)})
			}
		}
		for key, line := range spec.verdicts {
			if !verdicts[key] {
				sev := vet.SeverityWarning

				ds = append(ds, vet.Diagnostic{Rule: "wire-parity", Severity: sev, File: bp, Line: line, Symbol: key, Message: fmt.Sprintf("Lean verdict %q absent from Go Verdict constants", key)})
			}
		}
		if len(spec.tags) > 0 && len(tags) == 0 {
			coverage.Limitations = append(coverage.Limitations, "no literal encoder tags for "+bp)
		}
		if len(spec.verdicts) > 0 && len(verdicts) == 0 {
			coverage.Limitations = append(coverage.Limitations, "no Go verdict constants for "+bp)
		}
		if len(spec.subkinds) > 0 && len(kinds) == 0 {
			coverage.Limitations = append(coverage.Limitations, "no literal extractor kinds for "+bp)
		}
		if len(spec.subkinds) > 0 {
			var subList []string
			for sk := range spec.subkinds {
				subList = append(subList, sk)
			}
			sort.Strings(subList)
			for _, sk := range subList {
				if !kinds[sk] {
					ds = append(ds, vet.Diagnostic{
						Rule:        "wire-parity",
						Severity:    vet.SeverityWarning,
						File:        spec.file,
						Line:        spec.subkinds[sk],
						Symbol:      sk,
						Message:     fmt.Sprintf("Lean bridge handles wire subkind %q but no Go extractor emits it", sk),
						Hint:        "implement Go extraction for this obligation kind or prune the unreachable bridge arm",
						TrustImpact: "literal extraction could not establish coverage of this bridge arm",
					})
				}
			}
		}
	}

	if len(handled) > 0 {
		for tag := range tags {
			if !handled[tag] {
				ds = append(ds, vet.Diagnostic{Rule: "wire-parity", Severity: vet.SeverityWarning, Symbol: tag, Message: fmt.Sprintf("no inspected Lean bridge handles Go tag %q", tag)})
			}
		}
	}
	return ds, nil
}

// checkGoFallbackVerdictParity checks whether Go fallback evaluators (eval*Go)
// return verdict strings that match the package's accepted-verdict constants
// (e.g., VerdictGoAccepted / VerdictModelAccepted).
func checkGoFallbackVerdictParity(pkg *parsedGoPkg) []vet.Diagnostic {
	// Collect Verdict* string constants declared in the package.
	verdictConsts := make(map[string]string) // constName -> stringValue
	verdictVals := make(map[string]bool)
	for _, f := range pkg.files {
		for _, decl := range f.ast.Decls {
			gd, ok := decl.(*ast.GenDecl)
			if !ok || gd.Tok != token.CONST {
				continue
			}
			for _, sp := range gd.Specs {
				vs, ok := sp.(*ast.ValueSpec)
				if !ok {
					continue
				}
				for i, name := range vs.Names {
					if !strings.HasPrefix(name.Name, "Verdict") || i >= len(vs.Values) {
						continue
					}
					if lit, ok := vs.Values[i].(*ast.BasicLit); ok && lit.Kind == token.STRING {
						val := literal(lit)
						verdictConsts[name.Name] = val
						verdictVals[val] = true
					}
				}
			}
		}
	}
	if len(verdictVals) == 0 {
		return nil
	}

	var ds []vet.Diagnostic
	for _, f := range pkg.files {
		for _, decl := range f.ast.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok || fn.Body == nil {
				continue
			}
			if !strings.HasPrefix(fn.Name.Name, "eval") || !strings.HasSuffix(fn.Name.Name, "Go") {
				continue
			}
			reported := make(map[string]bool)
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				ret, ok := n.(*ast.ReturnStmt)
				if !ok || len(ret.Results) == 0 {
					return true
				}
				lit, ok := ret.Results[0].(*ast.BasicLit)
				if !ok || lit.Kind != token.STRING {
					return true
				}
				val := literal(lit)
				if !isVerdictLikeLiteral(val) || verdictVals[val] || reported[val] {
					return true
				}
				reported[val] = true
				file, line := posFileLine(pkg.fset, ret.Pos(), f.path)
				expected := make([]string, 0, len(verdictVals))
				for v := range verdictVals {
					expected = append(expected, v)
				}
				sort.Strings(expected)
				ds = append(ds, vet.Diagnostic{
					Rule:        "wire-parity",
					Severity:    vet.SeverityWarning,
					File:        file,
					Line:        line,
					Symbol:      fn.Name.Name,
					Message:     fmt.Sprintf("%s returns legacy verdict %q, which is not in package Verdict* set [%s]", fn.Name.Name, val, strings.Join(expected, ", ")),
					Hint:        "return VerdictGoAccepted / VerdictFinding / VerdictUnknown constants instead of raw string literals",
					TrustImpact: "go_fallback verdicts fail to match accepted checks and can be misclassified as findings",
				})
				return true
			})
		}
	}
	return ds
}

func isVerdictLikeLiteral(s string) bool {
	switch s {
	case "PROVED", "COUNTEREXAMPLE", "MODEL_ACCEPTED", "GO_ACCEPTED", "FINDING", "UNKNOWN", "PASS", "FAIL":
		return true
	}
	return false
}

// collectGoExtractedKinds scans non-fallback Go extractor functions for struct
// literals setting `kind: "..."` on trace structs.
func collectGoExtractedKinds(pkgs []*parsedGoPkg) map[string]bool {
	kinds := make(map[string]bool)
	for _, pkg := range pkgs {
		for _, f := range pkg.files {
			for _, decl := range f.ast.Decls {
				fn, ok := decl.(*ast.FuncDecl)
				if !ok || fn.Body == nil {
					continue
				}
				// Ignore Go fallback evaluators when counting emitted extractor kinds.
				if strings.HasPrefix(fn.Name.Name, "eval") && strings.HasSuffix(fn.Name.Name, "Go") {
					continue
				}
				ast.Inspect(fn.Body, func(n ast.Node) bool {
					kv, ok := n.(*ast.KeyValueExpr)
					if !ok {
						return true
					}
					k, ok1 := kv.Key.(*ast.Ident)
					v, ok2 := kv.Value.(*ast.BasicLit)
					if ok1 && ok2 && k.Name == "kind" && v.Kind == token.STRING {
						kinds[literal(v)] = true
					}
					return true
				})
			}
		}
	}
	return kinds
}

func findLeanBridgeFiles(leanRoot string) ([]string, error) {
	if leanRoot == "" {
		return nil, nil
	}
	var out []string
	err := filepath.WalkDir(leanRoot, func(path string, d fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if d.IsDir() {
			if path != leanRoot && (d.Name() == ".lake" || d.Name() == ".git") {
				return filepath.SkipDir
			}
			return nil
		}
		if filepath.Ext(d.Name()) != ".lean" {
			return nil
		}
		data, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		if reExportAttr.MatchString(leanlex.Mask(string(data), false)) {
			out = append(out, path)
		}
		return nil
	})
	if err != nil {
		return nil, err
	}
	sort.Strings(out)
	return out, nil
}

func parseLeanBridgeSpec(path string) (*leanBridgeSpec, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read Lean bridge %s: %w", path, err)
	}
	lines := strings.Split(leanlex.Mask(string(data), true), "\n")
	code := strings.Split(leanlex.Mask(string(data), false), "\n")
	spec := &leanBridgeSpec{
		file:     path,
		tags:     make(map[string]int),
		subkinds: make(map[string]int),
		verdicts: make(map[string]int),
	}
	for i, ln := range lines {
		if m := reExportAttr.FindStringSubmatch(code[i]); m != nil {
			spec.exports = append(spec.exports, m[1])
		}
		if m := reWireTagArm.FindStringSubmatch(ln); m != nil {
			spec.tags[m[1]] = i + 1
		}
		if m := reWireSubkind.FindStringSubmatch(ln); m != nil {
			if _, exists := spec.subkinds[m[1]]; !exists {
				spec.subkinds[m[1]] = i + 1
			}
		}
		for _, m := range reLeanVerdict.FindAllStringSubmatch(ln, -1) {
			spec.verdicts[m[1]] = i + 1
		}
	}
	return spec, nil
}

// checkBridgeIslands checks:
//  1. Duplicate Go `package main` CLIs bridging into the same Lean root.
//  2. Lean verification subsystems (e.g. PTX/Execution/<Sub>, tools/ptxlift)
//     that contain theorems but are not referenced by any inspected Go bridge.
func checkBridgeIslands(pkgs []*parsedGoPkg, leanRoot string, extra []string) ([]vet.Diagnostic, error) {
	var ds []vet.Diagnostic

	// 1. Detect duplicate main bridge packages targeting overlapping Lean files.
	var mainPkgs []*parsedGoPkg
	goAllSrc := make([]string, 0, len(pkgs)*4)
	for _, pkg := range pkgs {
		if pkg.name == "main" && hasBridge(pkg) {
			mainPkgs = append(mainPkgs, pkg)
		}
		for _, f := range pkg.files {
			goAllSrc = append(goAllSrc, f.src)
		}
	}
	if len(mainPkgs) > 1 {
		dirs := make([]string, 0, len(mainPkgs))
		for _, p := range mainPkgs {
			dirs = append(dirs, p.dir)
		}
		ds = append(ds, vet.Diagnostic{
			Rule:     "bridge-islands",
			Severity: vet.SeverityWarning,
			File:     mainPkgs[0].dir,
			Symbol:   "package main",
			Message:  fmt.Sprintf("multiple Go main bridge packages inspected (%s); risk of extractor/verdict drift", strings.Join(dirs, ", ")),
			Hint:     "consolidate on one canonical bridge CLI or share one extractor package",
		})
	}

	if leanRoot == "" || len(pkgs) == 0 {
		return ds, nil
	}

	joinedGo := strings.Join(goAllSrc, "\n")

	// Check notable verification subdirectories under leanRoot.
	for _, sub := range extra {
		if !filepath.IsLocal(sub) {
			return nil, fmt.Errorf("non-local subsystem: %s", sub)
		}
		subDir := filepath.Join(leanRoot, sub)
		info, err := os.Stat(subDir)
		if err != nil || !info.IsDir() {
			continue
		}
		base := filepath.Base(sub)
		// Check if any Go file references this subsystem by path or module name.
		if !strings.Contains(joinedGo, sub) && !strings.Contains(joinedGo, base) {
			ds = append(ds, vet.Diagnostic{
				Rule:        "bridge-islands",
				Severity:    vet.SeverityWarning,
				File:        subDir,
				Symbol:      base,
				Message:     fmt.Sprintf("Lean verification subsystem %s has zero references from inspected Go bridge packages", sub),
				Hint:        "wire this subsystem into the primary Go bridge or mark it explicitly standalone",
				TrustImpact: "formal proofs in this subsystem do not participate in CLI verdicts",
			})
		}
	}

	return ds, nil
}

func literal(lit *ast.BasicLit) string {
	s, _ := strconv.Unquote(lit.Value)
	return s
}

func hasBridge(pkg *parsedGoPkg) bool {
	for _, f := range pkg.files {
		if strings.Contains(f.src, "purego.") || strings.Contains(f.src, "golean/") || strings.Contains(f.src, "@[export ") {
			return true
		}
	}
	return false
}
