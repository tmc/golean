package synthesis

import (
	"testing"
	"time"

	"github.com/tmc/golean/expr"
)

func TestASTBridgeRoundTrip(t *testing.T) {
	// ∀ {α : Type u}, α → α
	syn := Expr{
		{Kind: "sort", Levels: []Level{{Kind: "succ", Args: []Level{{Kind: "param", Index: 0}}}}},
		{Kind: "bvar", Index: 0},
		{Kind: "forall", Binder: "default", Hint: "_", Args: []int{1, 1}},
		{Kind: "forall", Binder: "implicit", Hint: "α", Args: []int{0, 2}},
	}
	ast, err := syn.ToAST([]string{"u"})
	if err != nil {
		t.Fatalf("ToAST: %v", err)
	}

	// Add an MData wrapper to verify FromAST strips metadata.
	wrapped := expr.NewMData(map[string]string{"note": "strip"}, ast)
	round, params, err := FromAST(wrapped, []expr.Name{expr.StrName("u")})
	if err != nil {
		t.Fatalf("FromAST: %v", err)
	}
	if len(params) != 1 || params[0] != "u" {
		t.Fatalf("params = %v, want [u]", params)
	}

	origID, err := syn.ID(1)
	if err != nil {
		t.Fatal(err)
	}
	roundID, err := round.ID(len(params))
	if err != nil {
		t.Fatal(err)
	}
	if origID != roundID {
		t.Fatalf("ID mismatch: %s vs %s", origID, roundID)
	}

	ast2, err := round.ToAST(params)
	if err != nil {
		t.Fatal(err)
	}
	if !expr.Equal(ast, ast2, true) {
		t.Fatalf("round-trip AST mismatch: %s vs %s", ast, ast2)
	}
}

func TestFromASTRejectionsAndSharing(t *testing.T) {
	nat := expr.NewConst(expr.StrName("Nat"))

	// Explicit rejection of FVar and MVar.
	if _, _, err := FromAST(expr.NewApp(nat, expr.NewFVar(expr.StrName("x"))), nil); err == nil {
		t.Fatal("FromAST accepted FVar")
	}
	if _, _, err := FromAST(expr.NewApp(nat, expr.NewMVar(expr.StrName("m"))), nil); err == nil {
		t.Fatal("FromAST accepted MVar")
	}
	if _, _, err := FromAST(expr.NewSort(expr.MVarLevel(expr.StrName("u"))), nil); err == nil {
		t.Fatal("FromAST accepted LevelMVar")
	}
	if _, _, err := FromAST(expr.NewSort(expr.Param(expr.StrName("u"))), nil); err == nil {
		t.Fatal("FromAST accepted undeclared universe parameter")
	}

	// Cycle rejection.
	cyc := &expr.App{}
	cyc.Fn = cyc
	cyc.Arg = nat
	if _, _, err := FromAST(cyc, nil); err == nil {
		t.Fatal("FromAST accepted cyclic Expr")
	}

	// ToAST rejections.
	badToAST := []struct {
		name   string
		e      Expr
		params []string
	}{
		{"empty", nil, nil},
		{"bad_param_index", Expr{{Kind: "sort", Levels: []Level{{Kind: "param", Index: 0}}}}, nil},
		{"open_node", Expr{{Kind: "open"}}, nil},
		{"forward_edge", Expr{{Kind: "bvar"}, {Kind: "app", Args: []int{0, 2}}}, nil},
	}
	for _, tc := range badToAST {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := tc.e.ToAST(tc.params); err == nil {
				t.Fatalf("ToAST(%s) succeeded, want error", tc.name)
			}
		})
	}

	// 40-level diamond DAG preserves O(V+E) node count in FromAST and ToAST.
	var cur expr.Expr = nat
	for range 40 {
		cur = expr.NewApp(cur, cur)
	}
	start := time.Now()
	syn, _, err := FromAST(cur, nil)
	if err != nil {
		t.Fatalf("FromAST diamond: %v", err)
	}
	if len(syn) != 41 {
		t.Fatalf("FromAST lost sharing: len(syn) = %d, want 41", len(syn))
	}
	if _, err := syn.ToAST(nil); err != nil {
		t.Fatalf("ToAST diamond: %v", err)
	}
	if elapsed := time.Since(start); elapsed > 200*time.Millisecond {
		t.Fatalf("40-level diamond FromAST+ToAST took %v", elapsed)
	}
}
