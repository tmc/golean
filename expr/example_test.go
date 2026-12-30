package expr_test

import (
	"fmt"

	"github.com/tmc/golean/expr"
)

func Example() {
	nat := expr.NewConst(expr.StrName("Nat"))
	id := expr.NewLam(expr.StrName("x"), nat, expr.NewBVar(0), expr.BinderDefault)
	decl := &expr.DefDecl{
		Name:  expr.StrName("Demo", "idNat"),
		Type:  expr.Arrow(nat, nat),
		Value: id,
	}
	fmt.Println(decl.Validate() == nil, id)
	// Output: true fun (x : Nat) => #0
}

func ExampleName_String() {
	n := expr.StrName("Lean", "Expr").Num(1).Append("a b")
	fmt.Println(n)
	// Output: Lean.Expr.1.«a b»
}

func ExampleInstantiateRev() {
	f := expr.NewConst(expr.StrName("f"))
	body := expr.Apps(f, expr.NewBVar(1), expr.NewBVar(0))
	inst := expr.InstantiateRev(body, expr.NewConst(expr.StrName("a")), expr.NewConst(expr.StrName("b")))
	fmt.Println(inst)
	// Output: f a b
}

func ExampleAbstract() {
	f := expr.NewConst(expr.StrName("f"))
	x := expr.StrName("x")
	y := expr.StrName("y")
	term := expr.Apps(f, expr.NewFVar(x), expr.NewFVar(y))
	fmt.Println(expr.Abstract(term, x, y))
	// Output: f #1 #0
}

func ExampleEqual() {
	nat := expr.NewConst(expr.StrName("Nat"))
	a := expr.NewLam(expr.StrName("x"), nat, expr.NewBVar(0), expr.BinderDefault)
	b := expr.NewLam(expr.StrName("y"), nat, expr.NewMData(nil, expr.NewBVar(0)), expr.BinderDefault)
	fmt.Println(expr.Equal(a, b, true), expr.Equal(a, b, false))
	// Output: true false
}

func ExampleCanonicalHash() {
	u := expr.StrName("u")
	v := expr.StrName("v")
	a := expr.NewForall(expr.StrName("α"), expr.NewSort(expr.Succ(expr.Param(u))), expr.NewBVar(0), expr.BinderDefault)
	b := expr.NewForall(expr.StrName("β"), expr.NewSort(expr.Succ(expr.Param(v))), expr.NewBVar(0), expr.BinderDefault)
	ha, _ := expr.CanonicalHash(a, []expr.Name{u})
	hb, _ := expr.CanonicalHash(b, []expr.Name{v})
	fmt.Println(ha == hb)
	// Output: true
}
