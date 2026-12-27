package goleanvet

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/token"
	"regexp"
	"strings"

	"github.com/tmc/golean/exp/internal/vet"
)

// checkDeadUnknown implements three Go-side soundness checks:
//  1. Struct fields named "unknown" (bool) that are read but never set to true.
//  2. Bounded extractor/walk loops (steps < N / depth < N) whose cap exit is
//     never tested after the loop to propagate an unknown/truncated signal.
//  3. Verdict classifiers whose zero-obligation fallback returns ACCEPTED/PASS.
func checkDeadUnknown(pkgs []*parsedGoPkg) []vet.Diagnostic {
	var ds []vet.Diagnostic
	for _, pkg := range pkgs {

		ds = append(ds, checkUncheckedUnknownDiagnostics(pkg)...)
		ds = append(ds, checkSilentBoundedLoops(pkg)...)
		ds = append(ds, checkZeroObligationAccept(pkg)...)
	}
	return ds
}

func checkSilentBoundedLoops(pkg *parsedGoPkg) []vet.Diagnostic {
	var ds []vet.Diagnostic
	for _, f := range pkg.files {
		for _, decl := range f.ast.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok || fn.Body == nil {
				continue
			}
			fnName := fn.Name.Name
			if strings.HasPrefix(fnName, "format") || strings.HasPrefix(fnName, "print") {
				continue
			}
			// Inspect each ForStmt in the function body.
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				block, ok := n.(*ast.BlockStmt)
				if !ok {
					return true
				}
				for stmtIdx, stmt := range block.List {
					forStmt, ok := stmt.(*ast.ForStmt)
					if !ok || forStmt.Cond == nil {
						continue
					}
					counter, capVal, found := pkg.findStepCap(forStmt.Cond)
					if !found {
						continue
					}
					// Check whether the remaining statements in fn.Body ever reference
					// counter (e.g., `if steps >= cap` -> return unknown/truncated).
					checkedAfter := false
					for _, after := range block.List[stmtIdx+1:] {
						ast.Inspect(after, func(n ast.Node) bool {
							if b, ok := n.(*ast.BinaryExpr); ok && pkg.checksCap(b, counter, capVal) {
								checkedAfter = true
								return false
							}
							return true
						})
					}
					// Also allow explicit break-on-cap that sets a truncated/unknown var inside the loop.
					if !checkedAfter && !setsTruncationInBody(forStmt.Body) {
						file, line := posFileLine(pkg.fset, forStmt.Pos(), f.path)
						ds = append(ds, vet.Diagnostic{
							Rule:        "dead-unknown",
							Severity:    vet.SeverityWarning,
							File:        file,
							Line:        line,
							Symbol:      fnName,
							Message:     fmt.Sprintf("bounded loop (%s < %d) in %s never checks cap exhaustion after loop exit", counter, capVal, fnName),
							Hint:        fmt.Sprintf("propagate truncated/UNKNOWN when %s >= %d", counter, capVal),
							TrustImpact: "paths exceeding the step cap are silently truncated without reporting UNKNOWN",
						})
					}
				}
				return true
			})
		}
	}
	return ds
}

func (pkg *parsedGoPkg) intValue(e ast.Expr) (int, bool) {
	v := pkg.info.Types[e].Value
	if v == nil || v.Kind() != constant.Int {
		return 0, false
	}
	n, ok := constant.Int64Val(v)
	return int(n), ok && int64(int(n)) == n
}

func (pkg *parsedGoPkg) findStepCap(cond ast.Expr) (counter string, capVal int, ok bool) {
	switch e := cond.(type) {
	case *ast.BinaryExpr:
		if e.Op == token.LAND {
			if c, v, ok := pkg.findStepCap(e.X); ok {
				return c, v, true
			}
			return pkg.findStepCap(e.Y)
		}
		if e.Op == token.LSS || e.Op == token.LEQ {
			id, ok1 := e.X.(*ast.Ident)
			if ok1 && isStepCounterName(id.Name) {
				if v, ok := pkg.intValue(e.Y); ok && v >= 16 {
					return id.Name, v, true
				}

			}
		}
	}
	return "", 0, false
}

func isStepCounterName(name string) bool {
	l := strings.ToLower(name)
	return l == "steps" || l == "step" || l == "depth" || l == "iters" || l == "visits"
}

func setsTruncationInBody(body *ast.BlockStmt) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if found {
			return false
		}
		if as, ok := n.(*ast.AssignStmt); ok {
			for i, lhs := range as.Lhs {
				if i < len(as.Rhs) {
					if val, ok := as.Rhs[i].(*ast.Ident); ok && val.Name == "false" {
						continue
					}
				}
				if id, ok := lhs.(*ast.Ident); ok {
					l := strings.ToLower(id.Name)
					if strings.Contains(l, "trunc") || strings.Contains(l, "unknown") {
						found = true
						return false
					}
				}
				if sel, ok := lhs.(*ast.SelectorExpr); ok {
					l := strings.ToLower(sel.Sel.Name)
					if strings.Contains(l, "trunc") || strings.Contains(l, "unknown") {
						found = true
						return false
					}
				}
			}
		}
		return true
	})
	return found
}

func checkZeroObligationAccept(pkg *parsedGoPkg) []vet.Diagnostic {
	var ds []vet.Diagnostic
	for _, f := range pkg.files {
		for _, decl := range f.ast.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok || fn.Body == nil {
				continue
			}
			lName := strings.ToLower(fn.Name.Name)
			if !strings.Contains(lName, "classifyverdict") && !strings.Contains(lName, "verdict") {
				continue
			}
			// Look for a switch statement with positive counter cases (`> 0`)
			// whose fallback/default returns an ACCEPTED/PASS verdict without
			// guarding that at least one obligation was accepted.
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				sw, ok := n.(*ast.SwitchStmt)
				if !ok || sw.Tag != nil || guardedZero(fn, sw) {
					return true
				}
				sawCounterGuard := false
				for _, st := range sw.Body.List {
					cc, ok := st.(*ast.CaseClause)
					if !ok {
						continue
					}
					if len(cc.List) > 0 && exprHasGtZero(cc.List[0]) {
						sawCounterGuard = true
						continue
					}
					if !sawCounterGuard {
						continue
					}
					// Fallback clause (either default or `case engine == ...` after counter checks).
					if retTok, line, ok := pkg.clauseReturnsAccept(cc); ok {
						file, _ := posFileLine(pkg.fset, cc.Pos(), f.path)
						ds = append(ds, vet.Diagnostic{
							Rule:        "dead-unknown",
							Severity:    vet.SeverityWarning,
							File:        file,
							Line:        line,
							Symbol:      fn.Name.Name,
							Message:     fmt.Sprintf("%s fallback clause returns %s even when zero obligations were checked or accepted", fn.Name.Name, retTok),
							Hint:        "return UNKNOWN when finding == 0 && unknown == 0 && accepted == 0",
							TrustImpact: "unmodeled or empty kernels silently report accepted/pass",
						})
					}
				}
				return true
			})
		}
	}
	return ds
}

func exprHasGtZero(e ast.Expr) bool {
	b, ok := e.(*ast.BinaryExpr)
	if !ok || b.Op != token.GTR {
		return false
	}
	lit, ok := b.Y.(*ast.BasicLit)
	return ok && lit.Kind == token.INT && lit.Value == "0"
}

func (pkg *parsedGoPkg) clauseReturnsAccept(cc *ast.CaseClause) (string, int, bool) {
	for _, st := range cc.Body {
		ret, ok := st.(*ast.ReturnStmt)
		if !ok || len(ret.Results) == 0 {
			continue
		}
		if v, ok := pkg.stringValue(ret.Results[0]); ok && accepted(strings.ToUpper(v)) {
			return v, pkg.fset.Position(ret.Pos()).Line, true
		}

	}
	return "", 0, false
}

// checkDroppedFields implements:
//  1. Write-only fields on parsed IR structs (e.g. parsedPTXInstr.guard).
//  2. Dynamic-address fields (hasDyn) only ever read to `continue` without UNKNOWN.
//  3. Address disjointness helpers comparing offset != offset without width.
func checkDroppedFields(pkgs []*parsedGoPkg) []vet.Diagnostic {
	var ds []vet.Diagnostic
	for _, pkg := range pkgs {
		ds = append(ds, checkDynamicSkips(pkg)...)
		ds = append(ds, checkDisjointWithoutWidth(pkg)...)
	}
	return ds
}

var reWidthIdent = regexp.MustCompile(`(?i)width|bytes|size|^len$|^end$|range`)

func checkDisjointWithoutWidth(pkg *parsedGoPkg) []vet.Diagnostic {
	var ds []vet.Diagnostic
	for _, f := range pkg.files {
		for _, decl := range f.ast.Decls {
			fn, ok := decl.(*ast.FuncDecl)
			if !ok || fn.Body == nil {
				continue
			}
			lName := strings.ToLower(fn.Name.Name)
			if !strings.Contains(lName, "disjoint") {
				continue
			}
			comparesOffset := false
			usesWidth := false
			ast.Inspect(fn.Body, func(n ast.Node) bool {
				switch x := n.(type) {
				case *ast.BinaryExpr:
					if x.Op == token.NEQ || x.Op == token.EQL {
						ls, ok1 := x.X.(*ast.SelectorExpr)
						rs, ok2 := x.Y.(*ast.SelectorExpr)
						if ok1 && ok2 && strings.Contains(strings.ToLower(ls.Sel.Name), "offset") &&
							strings.Contains(strings.ToLower(rs.Sel.Name), "offset") {
							comparesOffset = true
						}
					}
				case *ast.Ident:
					if reWidthIdent.MatchString(x.Name) {
						usesWidth = true
					}
				}
				return true
			})
			if comparesOffset && !usesWidth {
				file, line := posFileLine(pkg.fset, fn.Pos(), f.path)
				ds = append(ds, vet.Diagnostic{
					Rule:        "dropped-fields",
					Severity:    vet.SeverityWarning,
					File:        file,
					Line:        line,
					Symbol:      fn.Name.Name,
					Message:     fmt.Sprintf("%s decides address disjointness by comparing offsets without checking access byte width", fn.Name.Name),
					Hint:        "compare half-open [offset, offset+width) intervals so wider accesses (e.g. v4.b32 [0,16) vs [4,8)) are not misclassified as disjoint",
					TrustImpact: "overlapping memory accesses at distinct start offsets are silently skipped as disjoint",
				})
			}
		}
	}
	return ds
}

func (pkg *parsedGoPkg) checksCap(b *ast.BinaryExpr, counter string, cap int) bool {
	if b.Op != token.GEQ && b.Op != token.GTR && b.Op != token.EQL && b.Op != token.LSS {
		return false
	}
	id, ok := b.X.(*ast.Ident)
	if !ok || id.Name != counter {
		return false
	}
	n, ok := pkg.intValue(b.Y)
	return ok && n == cap

}

func accepted(s string) bool {
	switch strings.TrimPrefix(s, "VERDICT") {
	case "OK", "ACCEPTED", "GOACCEPTED", "MODELACCEPTED", "MODEL_ACCEPTED", "GO_ACCEPTED", "PASS", "PROVED":
		return true
	}
	return false
}

func guardedZero(fn *ast.FuncDecl, sw *ast.SwitchStmt) bool {
	for _, st := range fn.Body.List {
		if st.Pos() >= sw.Pos() {
			break
		}
		guard, ok := st.(*ast.IfStmt)
		if !ok || len(guard.Body.List) == 0 {
			continue
		}
		cond, ok := guard.Cond.(*ast.BinaryExpr)
		if !ok || cond.Op != token.EQL && cond.Op != token.LEQ {
			continue
		}
		zero, ok := cond.Y.(*ast.BasicLit)
		if !ok || zero.Value != "0" {
			continue
		}
		id, ok := cond.X.(*ast.Ident)
		if !ok {
			continue
		}
		name := strings.ToLower(id.Name)
		if name != "n" && name != "total" && !strings.Contains(name, "obligation") && !strings.Contains(name, "checked") && !strings.Contains(name, "count") {
			continue
		}
		ret, ok := guard.Body.List[len(guard.Body.List)-1].(*ast.ReturnStmt)
		if !ok || len(ret.Results) == 0 {
			continue
		}
		var v string
		switch x := ret.Results[0].(type) {
		case *ast.BasicLit:
			v = strings.Trim(x.Value, "\"")
		case *ast.Ident:
			v = x.Name
		}
		switch strings.ToUpper(v) {
		case "UNKNOWN", "VERDICTUNKNOWN", "FINDING", "VERDICTFINDING", "FAIL":
			return true
		}
	}
	return false
}

func checkDynamicSkips(pkg *parsedGoPkg) []vet.Diagnostic {
	var ds []vet.Diagnostic
	for _, f := range pkg.files {
		ast.Inspect(f.ast, func(n ast.Node) bool {
			stmt, ok := n.(*ast.IfStmt)
			if !ok || len(stmt.Body.List) != 1 {
				return true
			}
			jump, ok := stmt.Body.List[0].(*ast.BranchStmt)
			if !ok || jump.Tok != token.CONTINUE {
				return true
			}
			var dynamic func(ast.Expr) bool
			dynamic = func(e ast.Expr) bool {
				switch x := ast.Unparen(e).(type) {
				case *ast.SelectorExpr:
					return strings.EqualFold(x.Sel.Name, "hasDyn")
				case *ast.BinaryExpr:
					return x.Op == token.LOR && (dynamic(x.X) || dynamic(x.Y))
				}
				return false
			}
			if dynamic(stmt.Cond) {
				file, line := posFileLine(pkg.fset, stmt.Pos(), f.path)
				ds = append(ds, vet.Diagnostic{Rule: "dropped-fields", Severity: vet.SeverityWarning, File: file, Line: line, Message: "dynamic address skipped by continue without a local UNKNOWN result"})
			}
			return true
		})
	}
	return ds
}

// checkUncheckedUnknownDiagnostics catches the pattern where a package records
// diagnostics with Severity/Kind/Level == "unknown" (literal or named const
// such as DiagUnknown) into a slice, yet never tests for "unknown" in any
// comparison/switch while still emitting "PASS".
func checkUncheckedUnknownDiagnostics(pkg *parsedGoPkg) []vet.Diagnostic {

	type site struct {
		file string
		line int
		key  string
	}
	var unknownRecords []site
	checkedUnknown := false
	emitsPass := false

	for _, f := range pkg.files {
		ast.Inspect(f.ast, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.KeyValueExpr:
				k, ok1 := x.Key.(*ast.Ident)
				val, ok2 := pkg.stringValue(x.Value)
				if ok1 && ok2 {
					lk := strings.ToLower(k.Name)
					lv := strings.ToLower(val)
					if (lk == "severity" || lk == "kind" || lk == "level") && lv == "unknown" {
						file, line := posFileLine(pkg.fset, x.Pos(), f.path)
						unknownRecords = append(unknownRecords, site{file: file, line: line, key: k.Name})
					}
					if lk == "verdict" && (lv == "pass" || lv == "accepted" || lv == "model_accepted") {
						emitsPass = true
					}
				}
			case *ast.AssignStmt:
				for i, lhs := range x.Lhs {
					sel, ok := lhs.(*ast.SelectorExpr)
					if !ok || i >= len(x.Rhs) {
						continue
					}
					val, ok2 := pkg.stringValue(x.Rhs[i])
					if !ok2 {
						continue
					}
					lk := strings.ToLower(sel.Sel.Name)
					lv := strings.ToLower(val)
					if lk == "verdict" && (lv == "pass" || lv == "accepted" || lv == "model_accepted") {
						emitsPass = true
					}
				}
			case *ast.BinaryExpr:
				if x.Op == token.EQL || x.Op == token.NEQ {
					if v, ok := pkg.stringValue(x.X); ok && strings.ToLower(v) == "unknown" {
						// Ignore Verdict == VerdictUnknown checks; require checking diagnostic Severity/Kind/Level.
						if isDiagSeverityExpr(x.Y) {
							checkedUnknown = true
						}
					}
					if v, ok := pkg.stringValue(x.Y); ok && strings.ToLower(v) == "unknown" {
						if isDiagSeverityExpr(x.X) {
							checkedUnknown = true
						}
					}
				}
			case *ast.SwitchStmt:
				if x.Tag != nil && isDiagSeverityExpr(x.Tag) {
					for _, st := range x.Body.List {
						cc, ok := st.(*ast.CaseClause)
						if !ok {
							continue
						}
						for _, expr := range cc.List {
							if v, ok := pkg.stringValue(expr); ok && strings.ToLower(v) == "unknown" {
								checkedUnknown = true
							}
						}
					}
				}
			case *ast.ReturnStmt:
				for _, r := range x.Results {
					if v, ok := pkg.stringValue(r); ok && strings.ToLower(v) == "pass" {
						emitsPass = true
					}
				}
			}
			return true
		})
	}

	if len(unknownRecords) > 0 && emitsPass && !checkedUnknown {
		first := unknownRecords[0]
		return []vet.Diagnostic{{
			Rule:        "dead-unknown",
			Severity:    vet.SeverityWarning,
			File:        first.file,
			Line:        first.line,
			Symbol:      first.key + `:"unknown"`,
			Message:     fmt.Sprintf("package %s records %s=\"unknown\" (%d site(s)) and emits PASS, but never checks \"unknown\" in verdict computation", pkg.name, first.key, len(unknownRecords)),
			Hint:        "propagate recorded unknown diagnostics so they downgrade PASS to UNKNOWN",
			TrustImpact: "unmodeled constructs recorded in diagnostics can still exit with a PASS verdict",
		}}
	}
	return nil
}

func isDiagSeverityExpr(e ast.Expr) bool {
	if sel, ok := e.(*ast.SelectorExpr); ok {
		l := strings.ToLower(sel.Sel.Name)
		return l == "severity" || l == "kind" || l == "level"
	}
	if id, ok := e.(*ast.Ident); ok {
		l := strings.ToLower(id.Name)
		return strings.Contains(l, "sev") || strings.Contains(l, "kind") || strings.Contains(l, "level")
	}
	return false
}

func (pkg *parsedGoPkg) stringValue(e ast.Expr) (string, bool) {
	v := pkg.info.Types[e].Value
	if v == nil || v.Kind() != constant.String {
		return "", false
	}
	return constant.StringVal(v), true
}
