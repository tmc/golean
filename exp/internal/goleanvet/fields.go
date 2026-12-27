package goleanvet

import (
	"fmt"
	"go/ast"
	"go/constant"
	"go/importer"
	"go/token"
	"go/types"
	"strings"

	"github.com/tmc/golean/exp/internal/vet"
)

// Resolve local fields even when some imports or declarations are incomplete.
// Never join selectors from unrelated receiver types by spelling.
func fieldChecks(pkg *parsedGoPkg, tracked []string) ([]vet.Diagnostic, bool) {
	info := types.Info{Defs: map[*ast.Ident]types.Object{}, Uses: map[*ast.Ident]types.Object{}, Types: map[ast.Expr]types.TypeAndValue{}}
	pkg.info = &info
	names := map[string]bool{"guard": true, "predicate": true, "pred": true}
	for _, s := range tracked {
		names[strings.ToLower(s)] = true
	}
	var files []*ast.File
	for _, f := range pkg.files {
		files = append(files, f.ast)
	}
	conf := types.Config{Importer: importer.Default(), Error: func(error) {}}
	_, err := conf.Check(pkg.name, pkg.fset, files, &info)
	type field struct {
		name               string
		unknown, read, set bool
		write              token.Pos
	}
	fields := map[*types.Var]*field{}
	for id, obj := range info.Defs {
		ts, ok := obj.(*types.TypeName)
		if !ok || ts.IsAlias() {
			continue
		}
		st, ok := ts.Type().Underlying().(*types.Struct)
		if !ok {
			continue
		}
		for f := range st.Fields() {
			if f.Embedded() {
				continue
			}
			unknown := (f.Name() == "Unknown" || f.Name() == "unknown") && types.Identical(f.Type(), types.Typ[types.Bool])
			if unknown || names[strings.ToLower(f.Name())] {
				fields[f.Origin()] = &field{name: id.Name + "." + f.Name(), unknown: unknown}
			}
		}
	}
	writes := map[*ast.Ident]bool{}
	record := func(obj types.Object, pos token.Pos, rhs ast.Expr) {
		v, ok := obj.(*types.Var)
		if !ok {
			return
		}
		f := fields[v.Origin()]
		if f == nil {
			return
		}
		if !f.write.IsValid() || pos < f.write {
			f.write = pos
		}
		val := info.Types[rhs].Value
		if val == nil || val.Kind() != constant.Bool || constant.BoolVal(val) {
			f.set = true
		}
	}
	for _, file := range files {
		ast.Inspect(file, func(n ast.Node) bool {
			switch x := n.(type) {
			case *ast.CompositeLit:
				typ := info.TypeOf(x)
				if typ == nil {
					return true
				}
				if ptr, ok := typ.(*types.Pointer); ok {
					typ = ptr.Elem()
				}
				st, ok := typ.Underlying().(*types.Struct)
				if !ok {
					return true
				}
				for i, e := range x.Elts {
					if kv, ok := e.(*ast.KeyValueExpr); ok {
						if id, ok := kv.Key.(*ast.Ident); ok {
							record(info.Uses[id], id.Pos(), kv.Value)
						}
					} else if i < st.NumFields() {
						record(st.Field(i), e.Pos(), e)
					}
				}
			case *ast.AssignStmt:
				for i, e := range x.Lhs {
					if s, ok := ast.Unparen(e).(*ast.SelectorExpr); ok {
						writes[s.Sel] = x.Tok == token.ASSIGN
						var rhs ast.Expr
						if len(x.Rhs) == len(x.Lhs) {
							rhs = x.Rhs[i]
						}
						record(info.Uses[s.Sel], s.Pos(), rhs)
					}
				}
			case *ast.UnaryExpr:
				if s, ok := ast.Unparen(x.X).(*ast.SelectorExpr); ok && x.Op == token.AND {
					record(info.Uses[s.Sel], s.Pos(), nil)
				}
			case *ast.SelectorExpr:
				if v, ok := info.Uses[x.Sel].(*types.Var); ok && !writes[x.Sel] {
					if f := fields[v.Origin()]; f != nil {
						f.read = true
					}
				}
			}
			return true
		})
	}
	var ds []vet.Diagnostic
	for v, f := range fields {
		d := vet.Diagnostic{Severity: vet.SeverityWarning, Symbol: f.name}
		switch {
		case f.unknown && f.read && !f.set:
			d.Rule = "dead-unknown"
			d.File, d.Line = posFileLine(pkg.fset, v.Pos(), pkg.dir)
			d.Message = fmt.Sprintf("%s is read but never assigned true in this package", f.name)
			d.Hint = "check truncation, unresolved addresses and unmodeled operations"
		case !f.unknown && f.write.IsValid() && !f.read:
			d.Rule = "dropped-fields"
			d.File, d.Line = posFileLine(pkg.fset, f.write, pkg.dir)
			d.Message = fmt.Sprintf("%s is written but has no direct reads in this package", f.name)
			d.Hint = "check that the extractor preserves this field"
		default:
			continue
		}

		ds = append(ds, d)
	}
	return ds, err == nil
}
