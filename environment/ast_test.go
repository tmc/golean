package environment

import (
	"slices"
	"testing"
	"time"

	"github.com/tmc/golean/expr"
)

func TestDecodeExprAllKinds(t *testing.T) {
	nodes := []Node{
		{Kind: "const", Value: "Nat []", Constant: "Nat"},
		{Kind: "bvar", Value: "0"},
		{Kind: "fvar", Value: "fv.1"},
		{Kind: "mvar", Value: "mv.0"},
		{Kind: "sort", Value: "max (u + 1) v"},
		{Kind: "nat", Value: "42"},
		{Kind: "string", Value: "hello"},
		{Kind: "proj", Value: "Prod 0", Args: []int{1}},
		{Kind: "metadata", Args: []int{7}},
		{Kind: "app", Args: []int{0, 5}},
		{Kind: "lambda", Value: "strict x", Args: []int{0, 1}},
		{Kind: "forall", Value: "inst α", Args: []int{4, 1}},
		{Kind: "let", Value: "true y", Args: []int{0, 5, 1}},
		{Kind: "app", Args: []int{10, 12}},
	}
	e, err := DecodeExpr(nodes)
	if err != nil {
		t.Fatalf("DecodeExpr: %v", err)
	}
	app, ok := e.(*expr.App)
	if !ok {
		t.Fatalf("root type = %T, want *expr.App", e)
	}
	lam, ok := app.Fn.(*expr.Lam)
	if !ok || lam.Binder != expr.BinderStrictImplicit || !lam.Name.Equal(expr.StrName("x")) {
		t.Fatalf("lambda = %#v", app.Fn)
	}
	letE, ok := app.Arg.(*expr.Let)
	if !ok || !letE.NonDep || !letE.Name.Equal(expr.StrName("y")) {
		t.Fatalf("let = %#v", app.Arg)
	}
	if !expr.HasFVars(nodesToExpr(t, nodes[:3])) {
		t.Fatal("expected HasFVars on decoded fvar")
	}
	if !expr.HasMVars(nodesToExpr(t, nodes[:4])) {
		t.Fatal("expected HasMVars on decoded mvar")
	}
}

func nodesToExpr(t *testing.T, nodes []Node) expr.Expr {
	t.Helper()
	e, err := DecodeExpr(nodes)
	if err != nil {
		t.Fatal(err)
	}
	return e
}

func TestDecodeBindersAndLevels(t *testing.T) {
	binders := []struct {
		raw  string
		want expr.BinderInfo
	}{
		{"default", expr.BinderDefault},
		{"implicit", expr.BinderImplicit},
		{"strict", expr.BinderStrictImplicit},
		{"strictImplicit", expr.BinderStrictImplicit},
		{"inst", expr.BinderInstImplicit},
		{"instImplicit", expr.BinderInstImplicit},
	}
	for _, tc := range binders {
		t.Run("binder_"+tc.raw, func(t *testing.T) {
			e, err := DecodeExpr([]Node{
				{Kind: "sort", Value: "0"},
				{Kind: "bvar", Value: "0"},
				{Kind: "forall", Value: tc.raw + " [anonymous]", Args: []int{0, 1}},
			})
			if err != nil {
				t.Fatal(err)
			}
			f := e.(*expr.Forall)
			if f.Binder != tc.want || !f.Name.IsAnonymous() {
				t.Fatalf("got (%v, %v), want (%v, anonymous)", f.Binder, f.Name, tc.want)
			}
		})
	}

	u := expr.Param(expr.StrName("u"))
	v := expr.Param(expr.StrName("v"))
	levels := []struct {
		raw  string
		want expr.Level
	}{
		{"zero", expr.Zero()},
		{"0", expr.Zero()},
		{"1", expr.Succ(expr.Zero())},
		{"u", u},
		{"u+1", expr.Succ(u)},
		{"u + 1", expr.Succ(u)},
		{"succ u", expr.Succ(u)},
		{"max u v", expr.Max(u, v)},
		{"max (u + 1) v", expr.Max(expr.Succ(u), v)},
		{"max u v + 1", expr.Succ(expr.Max(u, v))},
		{"imax u (v + 1)", expr.IMax(u, expr.Succ(v))},
		{"Foo.«a b» + 1", expr.Succ(expr.Param(expr.StrName("Foo", "a b")))},
		{"«u + 1»", expr.Param(expr.StrName("u + 1"))},
		{"?m.1", expr.MVarLevel(expr.Name{{Text: "m"}, {Text: "1", Numeric: true}})},
	}
	for _, tc := range levels {
		t.Run("level_"+tc.raw, func(t *testing.T) {
			e, err := DecodeExpr([]Node{{Kind: "sort", Value: tc.raw}})
			if err != nil {
				t.Fatalf("DecodeExpr(sort %q): %v", tc.raw, err)
			}
			s := e.(*expr.Sort)
			if !s.Level.Equal(tc.want) {
				t.Fatalf("level %q = %s, want %s", tc.raw, s.Level, tc.want)
			}
		})
	}

	// Quoted brackets/spaces inside const value and level list.
	e, err := DecodeExpr([]Node{{Kind: "const", Value: "Foo.«x [u]» [«a [b]», max u v + 1]"}})
	if err != nil {
		t.Fatalf("quoted const: %v", err)
	}
	c := e.(*expr.Const)
	if !c.Name.Equal(expr.StrName("Foo", "x [u]")) || len(c.Levels) != 2 {
		t.Fatalf("decoded const = %#v", c)
	}
	if !c.Levels[0].Equal(expr.Param(expr.StrName("a [b]"))) || !c.Levels[1].Equal(expr.Succ(expr.Max(u, v))) {
		t.Fatalf("decoded const levels = %v", c.Levels)
	}
}

func TestDeclarationASTAndHashAlignment(t *testing.T) {
	exprA := []Node{
		{Kind: "const", Value: "Nat []"},
		{Kind: "const", Value: "Eq [1]"},
		{Kind: "app", Args: []int{1, 0}},
		{Kind: "bvar", Value: "0"},
		{Kind: "app", Args: []int{2, 3}},
		{Kind: "app", Args: []int{4, 3}},
		{Kind: "forall", Value: "default x", Args: []int{0, 5}},
	}
	exprB := []Node{
		{Kind: "const", Value: "Nat []"},
		{Kind: "const", Value: "Eq [1]"},
		{Kind: "app", Args: []int{1, 0}},
		{Kind: "bvar", Value: "0"},
		{Kind: "metadata", Args: []int{3}},
		{Kind: "app", Args: []int{2, 4}},
		{Kind: "app", Args: []int{5, 3}},
		{Kind: "forall", Value: "default y", Args: []int{0, 6}},
	}
	exprImp := slices.Clone(exprA)
	exprImp[6] = Node{Kind: "forall", Value: "implicit x", Args: []int{0, 5}}

	dA := &Declaration{Name: "A", TypeExpr: exprA}
	dB := &Declaration{Name: "B", TypeExpr: exprB}
	dImp := &Declaration{Name: "Imp", TypeExpr: exprImp}

	if _, err := dA.BodyAST(); err == nil {
		t.Fatal("expected error for unavailable body")
	}

	astA, err := dA.TypeAST()
	if err != nil {
		t.Fatal(err)
	}
	astB, err := dB.TypeAST()
	if err != nil {
		t.Fatal(err)
	}
	astImp, err := dImp.TypeAST()
	if err != nil {
		t.Fatal(err)
	}

	if !expr.Equal(astA, astB, true) || expr.Equal(astA, astB, false) {
		t.Fatal("AST alpha-equivalence mismatch with metadata")
	}
	if expr.Equal(astA, astImp, true) {
		t.Fatal("AST failed to distinguish implicit vs default binder")
	}

	envCanA, _ := CanonicalTypeHash(nil, exprA)
	envCanB, _ := CanonicalTypeHash(nil, exprB)
	envExA, _ := ExactTypeHash(nil, exprA)
	envExB, _ := ExactTypeHash(nil, exprB)

	astCanA, _ := expr.CanonicalHash(astA, nil)
	astCanB, _ := expr.CanonicalHash(astB, nil)
	astExA, _ := expr.ExactHash(astA, nil)
	astExB, _ := expr.ExactHash(astB, nil)

	if (envCanA == envCanB) != (astCanA == astCanB) {
		t.Fatalf("CanonicalHash alignment mismatch: env=%t ast=%t", envCanA == envCanB, astCanA == astCanB)
	}
	if (envExA == envExB) != (astExA == astExB) {
		t.Fatalf("ExactHash alignment mismatch: env=%t ast=%t", envExA == envExB, astExA == astExB)
	}

	// Universe-renamed expressions align too.
	uA := []Node{
		{Kind: "sort", Value: "u+1"},
		{Kind: "const", Value: "List [u]"},
		{Kind: "app", Args: []int{1, 0}},
	}
	uB := []Node{
		{Kind: "sort", Value: "v+1"},
		{Kind: "const", Value: "List [v]"},
		{Kind: "app", Args: []int{1, 0}},
	}
	astUA := nodesToExpr(t, uA)
	astUB := nodesToExpr(t, uB)
	hUA, _ := expr.CanonicalHash(astUA, []expr.Name{expr.StrName("u")})
	hUB, _ := expr.CanonicalHash(astUB, []expr.Name{expr.StrName("v")})
	if hUA != hUB {
		t.Fatal("universe-renamed AST canonical hashes differ")
	}
}

func TestDecodeExprErrorsAndDeepDAG(t *testing.T) {
	badCases := []struct {
		name  string
		nodes []Node
	}{
		{"empty", nil},
		{"cycle", []Node{{Kind: "app", Args: []int{0, 0}}}},
		{"forward", []Node{{Kind: "bvar", Value: "0"}, {Kind: "app", Args: []int{0, 2}}}},
		{"bad_binder", []Node{{Kind: "sort", Value: "0"}, {Kind: "bvar", Value: "0"}, {Kind: "lambda", Value: "weird x", Args: []int{0, 1}}}},
		{"bad_let", []Node{{Kind: "sort", Value: "0"}, {Kind: "bvar", Value: "0"}, {Kind: "bvar", Value: "0"}, {Kind: "let", Value: "maybe x", Args: []int{0, 1, 2}}}},
		{"bad_nat", []Node{{Kind: "nat", Value: "-5"}}},
		{"bad_proj", []Node{{Kind: "bvar", Value: "0"}, {Kind: "proj", Value: "Prod -1", Args: []int{0}}}},
		{"unknown_kind", []Node{{Kind: "bogus"}}},
	}
	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := DecodeExpr(tc.nodes); err == nil {
				t.Fatalf("DecodeExpr(%s) succeeded, want error", tc.name)
			}
		})
	}

	// 40-level diamond DAG preserves sharing in O(V+E).
	nodes := make([]Node, 41)
	nodes[0] = Node{Kind: "const", Value: "Nat []"}
	for i := 1; i <= 40; i++ {
		nodes[i] = Node{Kind: "app", Args: []int{i - 1, i - 1}}
	}
	start := time.Now()
	e, err := DecodeExpr(nodes)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := expr.CanonicalHash(e, nil); err != nil {
		t.Fatal(err)
	}
	if elapsed := time.Since(start); elapsed > 200*time.Millisecond {
		t.Fatalf("40-level diamond DecodeExpr+CanonicalHash took %v", elapsed)
	}
}
