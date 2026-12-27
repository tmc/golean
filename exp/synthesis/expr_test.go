package synthesis

import (
	"fmt"
	"testing"
)

func ExampleExpr_ID() {
	a := Expr{{Kind: "sort", Levels: []Level{{Kind: "zero"}}}, {Kind: "bvar"}, {Kind: "forall", Binder: "default", Hint: "p", Args: []int{0, 1}}}
	h, _ := a.ID(0)
	a[2].Hint = "q"
	other, _ := a.ID(0)
	fmt.Println(h == other)
	// Output: true
}

func TestScope(t *testing.T) {
	x := Node{Kind: "bvar"}
	n := constant("Nat")[0]
	lam := Node{Kind: "lambda", Binder: "implicit", Args: []int{0, 1}}
	app := Node{Kind: "app", Args: []int{2, 1}}
	let := Node{Kind: "let", Args: []int{0, 1, 2}}
	for _, tc := range []struct {
		name  string
		e     Expr
		valid bool
	}{
		{"closed", Expr{n, x, lam}, true},
		{"shared open", Expr{n, x, lam, app}, false},
		{"unbound domain", Expr{x, n, lam}, false},
		{"let value", Expr{n, x, n, let}, false},
		{"let body", Expr{n, n, x, let}, true},
		{"forward edge", Expr{n, x, app}, false},
		{"unreachable", Expr{x, n}, false},
		{"mvar", Expr{{Kind: "mvar"}}, false},
		{"numeric", Expr{{Kind: "nat", Literal: "-1"}}, false},
		{"level", Expr{{Kind: "sort", Levels: []Level{{Kind: "param"}}}}, false},
		{"unknown binder", Expr{n, x, {Kind: "forall", Args: []int{0, 1}}}, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			_, err := tc.e.ID(0)
			if (err == nil) != tc.valid {
				t.Fatalf("ID: %v", err)
			}
		})
	}
}

func TestStructure(t *testing.T) {
	id := func(e Expr) string {
		t.Helper()
		h, err := e.ID(0)
		if err != nil {
			t.Fatal(err)
		}
		return h
	}
	n := constant("Nat")[0]
	a := Expr{n, {Kind: "app", Args: []int{0, 0}}}
	b := Expr{n, n, {Kind: "app", Args: []int{0, 1}}}
	if id(a) != id(b) {
		t.Fatal("DAG sharing changed identity")
	}
	x := Expr{n, {Kind: "bvar"}, {Kind: "lambda", Binder: "implicit", Args: []int{0, 1}}}
	h := id(x)
	x[2].Binder = "instImplicit"
	if h == id(x) {
		t.Fatal("lost binder kind")
	}
	if id(constant("A.B")) == id(Expr{{Kind: "const", Name: []Component{{Text: "A.B"}}}}) {
		t.Fatal("lost name components")
	}
	if id(constant("2")) == id(Expr{{Kind: "const", Name: []Component{{Text: "2", Numeric: true}}}}) {
		t.Fatal("lost numeric name kind")
	}
}
