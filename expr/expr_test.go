package expr

import (
	"strings"
	"testing"
	"time"
)

func TestName(t *testing.T) {
	t.Run("anonymous", func(t *testing.T) {
		var anon Name
		if !anon.IsAnonymous() {
			t.Fatal("nil Name should be anonymous")
		}
		if anon.String() != "[anonymous]" {
			t.Fatalf("anon.String() = %q, want [anonymous]", anon.String())
		}
		parsed, err := ParseName("[anonymous]")
		if err != nil || !parsed.IsAnonymous() {
			t.Fatalf("ParseName([anonymous]) = %v, %v", parsed, err)
		}
	})

	t.Run("build_and_immutability", func(t *testing.T) {
		base := make(Name, 1, 4)
		base[0] = Component{Text: "Nat"}
		a := base.Append("add")
		b := base.Num(0)
		if a.String() != "Nat.add" {
			t.Fatalf("a = %q, want Nat.add", a)
		}
		if b.String() != "Nat.0" {
			t.Fatalf("b = %q, want Nat.0", b)
		}
		if !a.Equal(StrName("Nat", "add")) {
			t.Fatalf("a != StrName(Nat, add)")
		}
	})

	t.Run("parse_and_format", func(t *testing.T) {
		cases := []struct {
			input string
			want  Name
			str   string
		}{
			{"Nat.add", StrName("Nat", "add"), "Nat.add"},
			{"Foo.0.bar", Name{{Text: "Foo"}, {Text: "0", Numeric: true}, {Text: "bar"}}, "Foo.0.bar"},
			{"«2»", StrName("2"), "«2»"},
			{"Foo.«a [b]».bar", StrName("Foo", "a [b]", "bar"), "Foo.«a [b]».bar"},
			{"«u + 1»", StrName("u + 1"), "«u + 1»"},
			{"«»", StrName(""), "«»"},
			{"α₁", StrName("α₁"), "α₁"},
		}
		for _, tc := range cases {
			got, err := ParseName(tc.input)
			if err != nil {
				t.Fatalf("ParseName(%q): %v", tc.input, err)
			}
			if !got.Equal(tc.want) {
				t.Fatalf("ParseName(%q) = %#v, want %#v", tc.input, got, tc.want)
			}
			if got.String() != tc.str {
				t.Fatalf("Name.String() = %q, want %q", got.String(), tc.str)
			}
			rt, err := ParseName(got.String())
			if err != nil || !rt.Equal(got) {
				t.Fatalf("round-trip ParseName(%q) = %#v, %v", got.String(), rt, err)
			}
		}
	})

	t.Run("invalid", func(t *testing.T) {
		for _, bad := range []string{"", "Nat.", ".Nat", "Nat..add", "«unclosed", "foo»bar", "«a»b", "a«b»"} {
			if _, err := ParseName(bad); err == nil {
				t.Errorf("ParseName(%q) succeeded, want error", bad)
			}
		}
	})
}

func TestLevel(t *testing.T) {
	u := Param(StrName("u"))
	v := Param(StrName("v"))

	if !(Level{}).Equal(Zero()) {
		t.Fatal("zero value Level should equal Zero()")
	}
	l := Max(Succ(u), IMax(v, Succ(Zero())))
	params := l.CollectParams()
	if len(params) != 2 || !params[0].Equal(StrName("u")) || !params[1].Equal(StrName("v")) {
		t.Fatalf("CollectParams = %v, want [u v]", params)
	}

	sub := l.Subst([]Name{StrName("u"), StrName("v")}, []Level{Zero(), Succ(Zero())})
	wantSub := Max(Succ(Zero()), IMax(Succ(Zero()), Succ(Zero())))
	if !sub.Equal(wantSub) {
		t.Fatalf("Subst = %s, want %s", sub, wantSub)
	}

	normCases := []struct {
		name string
		in   Level
		want Level
	}{
		{"imax_zero", IMax(u, Zero()), Zero()},
		{"imax_succ", IMax(u, Succ(v)), Max(u, Succ(v))},
		{"imax_self", IMax(u, u), u},
		{"max_zero_left", Max(Zero(), u), u},
		{"max_zero_right", Max(u, Zero()), u},
		{"max_self", Max(u, u), u},
		{"max_subsumed_num", Max(Succ(Zero()), Succ(u)), Succ(u)},
		{"max_common_offset", Max(Succ(u), Succ(v)), Succ(Max(u, v))},
		{"max_comm", Max(v, u), Max(u, v)},
	}
	for _, tc := range normCases {
		t.Run(tc.name, func(t *testing.T) {
			got := tc.in.Normalize()
			if !got.Equal(tc.want) {
				t.Fatalf("Normalize(%s) = %s, want %s", tc.in, got, tc.want)
			}
		})
	}
}

func TestPredicatesAndLiterals(t *testing.T) {
	if _, err := NatLit("-1"); err == nil {
		t.Fatal("NatLit accepted -1")
	}
	if _, err := NatLit("01"); err == nil {
		t.Fatal("NatLit accepted 01")
	}
	if _, err := StrLit("\xff"); err == nil {
		t.Fatal("StrLit accepted invalid utf-8")
	}

	nat := NewConst(StrName("Nat"))
	x := NewBVar(0)
	y := NewBVar(1)
	lam := NewLam(StrName("x"), nat, NewApp(x, y), BinderImplicit)

	if !HasLooseBVars(lam) {
		t.Fatal("expected loose bvar in lam")
	}
	if got := LooseBVarRange(lam); got != 1 {
		t.Fatalf("LooseBVarRange = %d, want 1", got)
	}

	closed := NewLam(StrName("y"), nat, lam, BinderDefault)
	if HasLooseBVars(closed) || LooseBVarRange(closed) != 0 {
		t.Fatalf("expected closed expr, got range %d", LooseBVarRange(closed))
	}

	fv := NewFVar(StrName("fv1"))
	mv := NewMVar(StrName("mv1"))
	if !HasFVars(NewApp(nat, fv)) || HasFVars(nat) {
		t.Fatal("HasFVars mismatch")
	}
	if !HasMVars(NewApp(nat, mv)) || !HasMVars(NewSort(MVarLevel(StrName("u")))) || HasMVars(nat) {
		t.Fatal("HasMVars mismatch")
	}

	sorryExpr := NewApp(NewConst(StrName("sorryAx"), Zero()), nat)
	if !HasSorry(sorryExpr) || HasSorry(nat) {
		t.Fatal("HasSorry mismatch")
	}

	used := UsedConstants(NewApp(NewConst(StrName("Eq"), Zero()), NewApp(nat, nat)))
	if len(used) != 2 || !used[0].Equal(StrName("Eq")) || !used[1].Equal(StrName("Nat")) {
		t.Fatalf("UsedConstants = %v, want [Eq Nat]", used)
	}
}

func TestSubstitutionAndAbstraction(t *testing.T) {
	nat := NewConst(StrName("Nat"))
	f := NewConst(StrName("f"))
	xID := StrName("x")
	yID := StrName("y")
	fx := NewFVar(xID)
	fy := NewFVar(yID)

	// Abstract [x, y] in (f x y) => f #1 #0
	body := Apps(f, fx, fy)
	abs := Abstract(body, xID, yID)
	wantAbs := Apps(f, NewBVar(1), NewBVar(0))
	if !Equal(abs, wantAbs, false) {
		t.Fatalf("Abstract = %s, want %s", abs, wantAbs)
	}

	// InstantiateRev(abs, fx, fy) => f x y
	roundTrip := InstantiateRev(abs, fx, fy)
	if !Equal(roundTrip, body, false) {
		t.Fatalf("InstantiateRev round-trip = %s, want %s", roundTrip, body)
	}

	// Instantiate shifts remaining loose bvars down and lifts arg's loose bvars under binders.
	// Body: fun (z : Nat) => (#1 #0 #2)  [BVar(1) is target for depth=1, BVar(2) shifts to BVar(1)]
	// Arg: (#0) [loose bvar referring outside, must lift to #1 inside `fun z => ...`]
	inner := NewLam(StrName("z"), nat, Apps(NewBVar(1), NewBVar(0), NewBVar(2)), BinderDefault)
	gotInst := Instantiate(inner, NewBVar(0))
	wantInst := NewLam(StrName("z"), nat, Apps(NewBVar(1), NewBVar(0), NewBVar(1)), BinderDefault)
	if !Equal(gotInst, wantInst, false) {
		t.Fatalf("Instantiate with lifting = %s, want %s", gotInst, wantInst)
	}

	// ReplaceFVar lifts loose bvars in replacement under binders.
	fvBody := NewLam(StrName("z"), nat, NewApp(NewBVar(0), fx), BinderDefault)
	gotRep := ReplaceFVar(fvBody, xID, NewBVar(0))
	wantRep := NewLam(StrName("z"), nat, NewApp(NewBVar(0), NewBVar(1)), BinderDefault)
	if !Equal(gotRep, wantRep, false) {
		t.Fatalf("ReplaceFVar = %s, want %s", gotRep, wantRep)
	}

	// InstantiateLevelParams
	u := StrName("u")
	poly := NewForall(StrName("α"), NewSort(Succ(Param(u))), NewBVar(0), BinderImplicit)
	mono := InstantiateLevelParams(poly, []Name{u}, []Level{Zero()})
	wantMono := NewForall(StrName("α"), NewSort(Succ(Zero())), NewBVar(0), BinderImplicit)
	if !Equal(mono, wantMono, false) {
		t.Fatalf("InstantiateLevelParams = %s, want %s", mono, wantMono)
	}
}

func TestWalkInspectTransform(t *testing.T) {
	nat := NewConst(StrName("Nat"))
	e := NewLam(StrName("x"), nat, NewLet(StrName("y"), nat, NewBVar(0), NewApp(NewBVar(0), NewBVar(1)), false), BinderDefault)

	var depths []int
	InspectDepth(e, func(node Expr, depth int) bool {
		if _, ok := node.(*BVar); ok {
			depths = append(depths, depth)
		}
		return true
	})
	// Let value is at binder depth 1; Let body App children are at binder depth 2.
	if len(depths) != 3 || depths[0] != 1 || depths[1] != 2 || depths[2] != 2 {
		t.Fatalf("InspectDepth bvar depths = %v, want [1 2 2]", depths)
	}

	// Transform preserving pointer when unchanged.
	unchanged := Transform(e, func(Expr) (Expr, bool) { return nil, false })
	if unchanged != e {
		t.Fatal("Transform allocated new nodes when unchanged")
	}

	// StripMData removes wrappers and preserves sharing.
	md := NewMData(map[string]string{"k": "v"}, nat)
	if got := StripMData(NewApp(md, md)); !Equal(got, NewApp(nat, nat), false) {
		t.Fatalf("StripMData = %s", got)
	}
}

func TestEqualAndHashes(t *testing.T) {
	nat := NewConst(StrName("Nat"))
	eq := NewConst(StrName("Eq"), Succ(Zero()))
	a := NewForall(StrName("x"), nat, Apps(eq, nat, NewBVar(0), NewBVar(0)), BinderDefault)
	b := NewForall(StrName("y"), nat, NewMData(map[string]string{"tag": "1"}, Apps(eq, nat, NewBVar(0), NewBVar(0))), BinderDefault)
	imp := NewForall(StrName("x"), nat, Apps(eq, nat, NewBVar(0), NewBVar(0)), BinderImplicit)

	if !Equal(a, b, true) {
		t.Fatal("Equal(stripMetadata=true) should treat alpha-equivalent + mdata terms as equal")
	}
	if Equal(a, b, false) {
		t.Fatal("Equal(stripMetadata=false) should distinguish mdata")
	}
	if Equal(a, imp, true) {
		t.Fatal("Equal should distinguish BinderDefault vs BinderImplicit")
	}

	ha, err := CanonicalHash(a, nil)
	if err != nil {
		t.Fatal(err)
	}
	hb, err := CanonicalHash(b, nil)
	if err != nil {
		t.Fatal(err)
	}
	if ha != hb {
		t.Fatalf("CanonicalHash mismatch: %s vs %s", ha, hb)
	}

	ea, _ := ExactHash(a, nil)
	eb, _ := ExactHash(b, nil)
	if ea == eb {
		t.Fatal("ExactHash failed to distinguish binder name / mdata")
	}

	// Universe parameter alpha-renaming.
	u := StrName("u")
	v := StrName("v")
	pu := NewForall(StrName("α"), NewSort(Succ(Param(u))), NewBVar(0), BinderDefault)
	pv := NewForall(StrName("β"), NewSort(Succ(Param(v))), NewBVar(0), BinderDefault)
	hpu, _ := CanonicalHash(pu, []Name{u})
	hpv, _ := CanonicalHash(pv, []Name{v})
	if hpu != hpv {
		t.Fatal("CanonicalHash failed universe alpha-equivalence")
	}
	epu, _ := ExactHash(pu, []Name{u})
	epv, _ := ExactHash(pv, []Name{v})
	if epu == epv {
		t.Fatal("ExactHash failed to distinguish universe parameter names")
	}

	// Pointer-sharing invariance.
	shared := NewApp(nat, nat)
	unshared := NewApp(NewConst(StrName("Nat")), NewConst(StrName("Nat")))
	hs, _ := CanonicalHash(shared, nil)
	hu, _ := CanonicalHash(unshared, nil)
	if hs != hu {
		t.Fatal("CanonicalHash changed under pointer sharing")
	}
}

func TestDeclValidate(t *testing.T) {
	nat := NewConst(StrName("Nat"))
	u := StrName("u")
	goodThm := &TheoremDecl{
		Name:   StrName("Demo", "id"),
		Params: []Name{u},
		Type:   NewForall(StrName("x"), nat, nat, BinderDefault),
		Value:  NewLam(StrName("x"), nat, NewBVar(0), BinderDefault),
	}
	if err := goodThm.Validate(); err != nil {
		t.Fatalf("valid TheoremDecl failed: %v", err)
	}

	cases := []struct {
		name string
		decl Decl
	}{
		{"nil_axiom", (*AxiomDecl)(nil)},
		{"anon_name", &AxiomDecl{Type: nat}},
		{"dup_param", &AxiomDecl{Name: StrName("A"), Params: []Name{u, u}, Type: nat}},
		{"loose_bvar", &AxiomDecl{Name: StrName("A"), Type: NewBVar(0)}},
		{"fvar", &AxiomDecl{Name: StrName("A"), Type: NewFVar(StrName("x"))}},
		{"mvar", &AxiomDecl{Name: StrName("A"), Type: NewMVar(StrName("m"))}},
		{"level_mvar", &AxiomDecl{Name: StrName("A"), Type: NewSort(MVarLevel(u))}},
		{"undeclared_param", &AxiomDecl{Name: StrName("A"), Type: NewSort(Param(u))}},
		{"nil_value_def", &DefDecl{Name: StrName("D"), Type: nat}},
		{"invalid_safety", &DefDecl{Name: StrName("D"), Type: nat, Value: NewBVar(0), Safety: Safety(99)}},
		{"nil_value_opaque", &OpaqueDecl{Name: StrName("O"), Type: nat}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if err := tc.decl.Validate(); err == nil {
				t.Fatalf("expected error for %s", tc.name)
			}
		})
	}
}

func TestCycleProtection(t *testing.T) {
	cyc := &App{}
	cyc.Fn = cyc
	cyc.Arg = NewConst(StrName("Nat"))

	count := 0
	Inspect(cyc, func(Expr) bool {
		count++
		return true
	})
	if count == 0 {
		t.Fatal("expected cycle to be visited at least once")
	}
	InspectDepth(cyc, func(Expr, int) bool { return true })
	_ = Transform(cyc, func(Expr) (Expr, bool) { return nil, false })
	_ = LooseBVarRange(cyc)
	_ = HasFVars(cyc)
	_ = HasMVars(cyc)
	_ = HasSorry(cyc)
	_ = UsedConstants(cyc)
	_ = Instantiate(cyc, NewConst(StrName("Nat")))
	_ = Abstract(cyc, StrName("x"))
	_ = ReplaceFVar(cyc, StrName("x"), NewConst(StrName("Nat")))
	_ = InstantiateLevelParams(cyc, []Name{StrName("u")}, []Level{Zero()})
	_ = StripMData(cyc)
	if !strings.Contains(cyc.String(), "<cycle>") {
		t.Fatalf("expected <cycle> in String(), got %q", cyc.String())
	}
	if _, err := CanonicalHash(cyc, nil); err == nil {
		t.Fatal("CanonicalHash accepted cyclic DAG")
	}
	if _, err := ExactHash(cyc, nil); err == nil {
		t.Fatal("ExactHash accepted cyclic DAG")
	}
	if err := (&AxiomDecl{Name: StrName("Cyc"), Type: cyc}).Validate(); err == nil {
		t.Fatal("Validate accepted cyclic DAG")
	}
}

func buildDiamondDAG(levels int, leaf Expr) Expr {
	cur := leaf
	for range levels {
		cur = NewApp(cur, cur)
	}
	return cur
}

func buildBinderDiamondDAG(levels int, leaf Expr) Expr {
	nat := NewConst(StrName("Nat"))
	cur := leaf
	for range levels {
		cur = NewLam(StrName("x"), nat, NewApp(cur, cur), BinderDefault)
	}
	return cur
}

func TestDeepDAGLinear(t *testing.T) {
	const levels = 40
	// 40-level diamond would have 2^40 (~1.1 trillion) unfolded nodes.
	leaf := NewApp(NewFVar(StrName("fv")), NewBVar(0))
	dag := buildDiamondDAG(levels, leaf)
	dagCopy := buildDiamondDAG(levels, NewApp(NewFVar(StrName("fv")), NewBVar(0)))
	binderDAG := buildBinderDiamondDAG(levels, NewApp(NewFVar(StrName("fv")), NewBVar(0)))

	start := time.Now()

	visited := 0
	Inspect(dag, func(Expr) bool {
		visited++
		return true
	})
	if visited != levels+3 {
		t.Fatalf("Inspect visited %d nodes, want %d", visited, levels+3)
	}
	InspectDepth(binderDAG, func(Expr, int) bool { return true })
	_ = Transform(dag, func(Expr) (Expr, bool) { return nil, false })
	_ = LooseBVarRange(dag)
	if !HasFVars(dag) || HasMVars(dag) || HasSorry(dag) {
		t.Fatal("unexpected predicate result on diamond DAG")
	}
	_ = UsedConstants(binderDAG)
	inst := Instantiate(dag, NewConst(StrName("Nat")))
	abs := Abstract(dag, StrName("fv"))
	rep := ReplaceFVar(binderDAG, StrName("fv"), NewBVar(0))
	_ = InstantiateLevelParams(dag, []Name{StrName("u")}, []Level{Zero()})
	_ = StripMData(NewMData(nil, dag))
	if !Equal(dag, dagCopy, true) {
		t.Fatal("Equal failed on identical 40-level diamond DAGs")
	}
	if _, err := CanonicalHash(dag, nil); err != nil {
		t.Fatal(err)
	}
	if _, err := ExactHash(dag, nil); err != nil {
		t.Fatal(err)
	}
	if _, err := CanonicalHash(inst, nil); err != nil {
		t.Fatal(err)
	}
	if _, err := CanonicalHash(abs, nil); err != nil {
		t.Fatal(err)
	}
	if _, err := CanonicalHash(rep, nil); err != nil {
		t.Fatal(err)
	}

	if elapsed := time.Since(start); elapsed > 500*time.Millisecond {
		t.Fatalf("40-level diamond DAG operations took %v (expected linear millisecond time)", elapsed)
	}
}

func BenchmarkDeepDAGCanonicalHash(b *testing.B) {
	dag := buildDiamondDAG(40, NewConst(StrName("Nat")))
	b.ResetTimer()
	for b.Loop() {
		if _, err := CanonicalHash(dag, nil); err != nil {
			b.Fatal(err)
		}
	}
}
