package expr

// Visitor is implemented by clients of [Walk].
type Visitor interface {
	Visit(node Expr) (w Visitor)
}

// Walk traverses node in pre-order using v. For each node, if v.Visit(node)
// returns a non-nil Visitor w, Walk visits each child of node with w.
//
// Walk memoizes visited Expr pointers so shared DAGs are traversed in O(V+E)
// time, and stops descending on cycles or past the maximum expression depth.
func Walk(v Visitor, node Expr) {
	if v == nil || node == nil {
		return
	}
	visited := make(map[Expr]struct{})
	visiting := make(map[Expr]bool)
	walkExpr(v, node, 0, visited, visiting)
}

func walkExpr(v Visitor, node Expr, depth int, visited map[Expr]struct{}, visiting map[Expr]bool) {
	if node == nil || depth > maxExprDepth || visiting[node] {
		return
	}
	if _, ok := visited[node]; ok {
		return
	}
	visited[node] = struct{}{}
	w := v.Visit(node)
	if w == nil {
		return
	}
	visiting[node] = true
	defer delete(visiting, node)

	switch n := node.(type) {
	case *App:
		walkExpr(w, n.Fn, depth+1, visited, visiting)
		walkExpr(w, n.Arg, depth+1, visited, visiting)
	case *Lam:
		walkExpr(w, n.Type, depth+1, visited, visiting)
		walkExpr(w, n.Body, depth+1, visited, visiting)
	case *Forall:
		walkExpr(w, n.Type, depth+1, visited, visiting)
		walkExpr(w, n.Body, depth+1, visited, visiting)
	case *Let:
		walkExpr(w, n.Type, depth+1, visited, visiting)
		walkExpr(w, n.Value, depth+1, visited, visiting)
		walkExpr(w, n.Body, depth+1, visited, visiting)
	case *Proj:
		walkExpr(w, n.Struct, depth+1, visited, visiting)
	case *MData:
		walkExpr(w, n.Inner, depth+1, visited, visiting)
	}
}

type inspector func(Expr) bool

func (f inspector) Visit(node Expr) Visitor {
	if f(node) {
		return f
	}
	return nil
}

// Inspect traverses an expression DAG in pre-order, calling fn for each
// distinct Expr node. If fn returns false, Inspect does not visit node's children.
func Inspect(node Expr, fn func(Expr) bool) {
	if fn == nil || node == nil {
		return
	}
	Walk(inspector(fn), node)
}

type depthKey struct {
	node  Expr
	depth int
}

// InspectDepth traverses an expression DAG in pre-order, passing the enclosing
// binder depth (incremented when descending into Lam.Body, Forall.Body, and
// Let.Body) to fn. If fn returns false, InspectDepth skips node's children.
//
// Visited (node, depth) pairs are memoized so shared DAGs run without
// exponential blowup, and cycles or excessive depth are safely bounded.
func InspectDepth(node Expr, fn func(node Expr, depth int) bool) {
	if fn == nil || node == nil {
		return
	}
	visited := make(map[depthKey]struct{})
	visiting := make(map[Expr]bool)
	inspectDepth(node, 0, 0, fn, visited, visiting)
}

func inspectDepth(node Expr, binderDepth, astDepth int, fn func(Expr, int) bool, visited map[depthKey]struct{}, visiting map[Expr]bool) {
	if node == nil || astDepth > maxExprDepth || visiting[node] {
		return
	}
	k := depthKey{node: node, depth: binderDepth}
	if _, ok := visited[k]; ok {
		return
	}
	visited[k] = struct{}{}
	if !fn(node, binderDepth) {
		return
	}
	visiting[node] = true
	defer delete(visiting, node)

	switch n := node.(type) {
	case *App:
		inspectDepth(n.Fn, binderDepth, astDepth+1, fn, visited, visiting)
		inspectDepth(n.Arg, binderDepth, astDepth+1, fn, visited, visiting)
	case *Lam:
		inspectDepth(n.Type, binderDepth, astDepth+1, fn, visited, visiting)
		inspectDepth(n.Body, binderDepth+1, astDepth+1, fn, visited, visiting)
	case *Forall:
		inspectDepth(n.Type, binderDepth, astDepth+1, fn, visited, visiting)
		inspectDepth(n.Body, binderDepth+1, astDepth+1, fn, visited, visiting)
	case *Let:
		inspectDepth(n.Type, binderDepth, astDepth+1, fn, visited, visiting)
		inspectDepth(n.Value, binderDepth, astDepth+1, fn, visited, visiting)
		inspectDepth(n.Body, binderDepth+1, astDepth+1, fn, visited, visiting)
	case *Proj:
		inspectDepth(n.Struct, binderDepth, astDepth+1, fn, visited, visiting)
	case *MData:
		inspectDepth(n.Inner, binderDepth, astDepth+1, fn, visited, visiting)
	}
}

// Transform applies fn in pre-order across node. If fn returns (repl, true),
// repl replaces node without descending into node's children. Otherwise
// Transform transforms node's children recursively and rebuilds node only if
// a child changed. Shared DAG pointers are memoized in O(V+E) time.
func Transform(node Expr, fn func(Expr) (Expr, bool)) Expr {
	if node == nil || fn == nil {
		return node
	}
	memo := make(map[Expr]Expr)
	visiting := make(map[Expr]bool)
	return transformExpr(node, 0, fn, memo, visiting)
}

func transformExpr(node Expr, astDepth int, fn func(Expr) (Expr, bool), memo map[Expr]Expr, visiting map[Expr]bool) Expr {
	if node == nil || astDepth > maxExprDepth || visiting[node] {
		return node
	}
	if res, ok := memo[node]; ok {
		return res
	}
	visiting[node] = true
	defer delete(visiting, node)

	if repl, done := fn(node); done {
		memo[node] = repl
		return repl
	}
	out := node
	switch n := node.(type) {
	case *App:
		fn2 := transformExpr(n.Fn, astDepth+1, fn, memo, visiting)
		arg2 := transformExpr(n.Arg, astDepth+1, fn, memo, visiting)
		if fn2 != n.Fn || arg2 != n.Arg {
			out = &App{Fn: fn2, Arg: arg2}
		}
	case *Lam:
		ty2 := transformExpr(n.Type, astDepth+1, fn, memo, visiting)
		body2 := transformExpr(n.Body, astDepth+1, fn, memo, visiting)
		if ty2 != n.Type || body2 != n.Body {
			out = &Lam{Name: n.Name, Type: ty2, Body: body2, Binder: n.Binder}
		}
	case *Forall:
		ty2 := transformExpr(n.Type, astDepth+1, fn, memo, visiting)
		body2 := transformExpr(n.Body, astDepth+1, fn, memo, visiting)
		if ty2 != n.Type || body2 != n.Body {
			out = &Forall{Name: n.Name, Type: ty2, Body: body2, Binder: n.Binder}
		}
	case *Let:
		ty2 := transformExpr(n.Type, astDepth+1, fn, memo, visiting)
		val2 := transformExpr(n.Value, astDepth+1, fn, memo, visiting)
		body2 := transformExpr(n.Body, astDepth+1, fn, memo, visiting)
		if ty2 != n.Type || val2 != n.Value || body2 != n.Body {
			out = &Let{Name: n.Name, Type: ty2, Value: val2, Body: body2, NonDep: n.NonDep}
		}
	case *Proj:
		s2 := transformExpr(n.Struct, astDepth+1, fn, memo, visiting)
		if s2 != n.Struct {
			out = &Proj{TypeName: n.TypeName, Index: n.Index, Struct: s2}
		}
	case *MData:
		inner2 := transformExpr(n.Inner, astDepth+1, fn, memo, visiting)
		if inner2 != n.Inner {
			out = &MData{Data: n.Data, Inner: inner2}
		}
	}
	memo[node] = out
	return out
}

// LooseBVarRange returns the smallest k such that every loose bound variable
// index in e is strictly less than k. A closed expression has range 0.
func LooseBVarRange(e Expr) int {
	if e == nil {
		return 0
	}
	memo := make(map[Expr]int)
	visiting := make(map[Expr]bool)
	return looseBVarRange(e, 0, memo, visiting)
}

func looseBVarRange(e Expr, depth int, memo map[Expr]int, visiting map[Expr]bool) int {
	if e == nil || depth > maxExprDepth || visiting[e] {
		return 0
	}
	if r, ok := memo[e]; ok {
		return r
	}
	visiting[e] = true
	var r int
	switch n := e.(type) {
	case *BVar:
		if n.Index >= 0 {
			r = n.Index + 1
		}
	case *App:
		r = max(looseBVarRange(n.Fn, depth+1, memo, visiting), looseBVarRange(n.Arg, depth+1, memo, visiting))
	case *Lam:
		b := looseBVarRange(n.Body, depth+1, memo, visiting)
		if b > 0 {
			b--
		}
		r = max(looseBVarRange(n.Type, depth+1, memo, visiting), b)
	case *Forall:
		b := looseBVarRange(n.Body, depth+1, memo, visiting)
		if b > 0 {
			b--
		}
		r = max(looseBVarRange(n.Type, depth+1, memo, visiting), b)
	case *Let:
		b := looseBVarRange(n.Body, depth+1, memo, visiting)
		if b > 0 {
			b--
		}
		r = max(looseBVarRange(n.Type, depth+1, memo, visiting), looseBVarRange(n.Value, depth+1, memo, visiting), b)
	case *Proj:
		r = looseBVarRange(n.Struct, depth+1, memo, visiting)
	case *MData:
		r = looseBVarRange(n.Inner, depth+1, memo, visiting)
	}
	delete(visiting, e)
	memo[e] = r
	return r
}

// HasLooseBVars reports whether e contains any unbound de Bruijn variables.
func HasLooseBVars(e Expr) bool {
	return LooseBVarRange(e) > 0
}

// HasFVars reports whether e contains any free variable ([FVar]) nodes.
func HasFVars(e Expr) bool {
	if e == nil {
		return false
	}
	memo := make(map[Expr]bool)
	visiting := make(map[Expr]bool)
	return hasFVars(e, 0, memo, visiting)
}

func hasFVars(e Expr, depth int, memo, visiting map[Expr]bool) bool {
	if e == nil || depth > maxExprDepth || visiting[e] {
		return false
	}
	if res, ok := memo[e]; ok {
		return res
	}
	visiting[e] = true
	var res bool
	switch n := e.(type) {
	case *FVar:
		res = true
	case *App:
		res = hasFVars(n.Fn, depth+1, memo, visiting) || hasFVars(n.Arg, depth+1, memo, visiting)
	case *Lam:
		res = hasFVars(n.Type, depth+1, memo, visiting) || hasFVars(n.Body, depth+1, memo, visiting)
	case *Forall:
		res = hasFVars(n.Type, depth+1, memo, visiting) || hasFVars(n.Body, depth+1, memo, visiting)
	case *Let:
		res = hasFVars(n.Type, depth+1, memo, visiting) || hasFVars(n.Value, depth+1, memo, visiting) || hasFVars(n.Body, depth+1, memo, visiting)
	case *Proj:
		res = hasFVars(n.Struct, depth+1, memo, visiting)
	case *MData:
		res = hasFVars(n.Inner, depth+1, memo, visiting)
	}
	delete(visiting, e)
	memo[e] = res
	return res
}

// HasMVars reports whether e contains any expression metavariables ([MVar]) or
// universe metavariables ([LevelMVar]).
func HasMVars(e Expr) bool {
	if e == nil {
		return false
	}
	memo := make(map[Expr]bool)
	visiting := make(map[Expr]bool)
	return hasMVars(e, 0, memo, visiting)
}

func hasMVars(e Expr, depth int, memo, visiting map[Expr]bool) bool {
	if e == nil || depth > maxExprDepth || visiting[e] {
		return false
	}
	if res, ok := memo[e]; ok {
		return res
	}
	visiting[e] = true
	var res bool
	switch n := e.(type) {
	case *MVar:
		res = true
	case *Sort:
		res = hasMVarLevel(n.Level, 0)
	case *Const:
		for _, l := range n.Levels {
			if hasMVarLevel(l, 0) {
				res = true
				break
			}
		}
	case *App:
		res = hasMVars(n.Fn, depth+1, memo, visiting) || hasMVars(n.Arg, depth+1, memo, visiting)
	case *Lam:
		res = hasMVars(n.Type, depth+1, memo, visiting) || hasMVars(n.Body, depth+1, memo, visiting)
	case *Forall:
		res = hasMVars(n.Type, depth+1, memo, visiting) || hasMVars(n.Body, depth+1, memo, visiting)
	case *Let:
		res = hasMVars(n.Type, depth+1, memo, visiting) || hasMVars(n.Value, depth+1, memo, visiting) || hasMVars(n.Body, depth+1, memo, visiting)
	case *Proj:
		res = hasMVars(n.Struct, depth+1, memo, visiting)
	case *MData:
		res = hasMVars(n.Inner, depth+1, memo, visiting)
	}
	delete(visiting, e)
	memo[e] = res
	return res
}

var sorryAxName = StrName("sorryAx")

// HasSorry reports whether e references Lean's `sorryAx` axiom.
func HasSorry(e Expr) bool {
	found := false
	Inspect(e, func(cur Expr) bool {
		if found {
			return false
		}
		if c, ok := cur.(*Const); ok && c.Name.Equal(sorryAxName) {
			found = true
			return false
		}
		return true
	})
	return found
}

// UsedConstants returns the distinct constant names referenced by [Const] nodes
// in e in deterministic traversal order.
func UsedConstants(e Expr) []Name {
	if e == nil {
		return nil
	}
	var out []Name
	seen := make(map[string]struct{})
	Inspect(e, func(cur Expr) bool {
		if c, ok := cur.(*Const); ok {
			k := c.Name.String()
			if _, exists := seen[k]; !exists {
				seen[k] = struct{}{}
				out = append(out, c.Name)
			}
		}
		return true
	})
	return out
}
