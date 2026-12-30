package expr

type substKey struct {
	node   Expr
	offset int
}

type liftKey struct {
	node   Expr
	cutoff int
	delta  int
}

// Instantiate replaces loose BVar(0) in body with arg and shifts remaining
// loose bound variables down by one.
func Instantiate(body, arg Expr) Expr {
	if body == nil || arg == nil {
		return body
	}
	return InstantiateRev(body, arg)
}

// InstantiateRev replaces loose BVar(0..n-1) in body with args[n-1..0]
// (matching Lean's Expr.instantiateRev) and shifts higher loose bound
// variables down by n.
func InstantiateRev(body Expr, args ...Expr) Expr {
	if body == nil || len(args) == 0 {
		return body
	}
	n := len(args)
	argLoose := make([]bool, n)
	for i, a := range args {
		argLoose[i] = HasLooseBVars(a)
	}
	rangeMemo := make(map[Expr]int)
	rangeVisit := make(map[Expr]bool)
	if looseBVarRange(body, 0, rangeMemo, rangeVisit) == 0 {
		return body
	}

	memo := make(map[substKey]Expr)
	visiting := make(map[Expr]bool)
	liftMemo := make(map[liftKey]Expr)

	var lift func(e Expr, cutoff, delta, depth int) Expr
	lift = func(e Expr, cutoff, delta, depth int) Expr {
		if e == nil || delta == 0 || depth > maxExprDepth || visiting[e] {
			return e
		}
		if looseBVarRange(e, 0, rangeMemo, rangeVisit) <= cutoff {
			return e
		}
		lk := liftKey{node: e, cutoff: cutoff, delta: delta}
		if res, ok := liftMemo[lk]; ok {
			return res
		}
		visiting[e] = true
		defer delete(visiting, e)

		out := e
		switch node := e.(type) {
		case *BVar:
			if node.Index >= cutoff {
				out = &BVar{Index: node.Index + delta}
			}
		case *App:
			fn2 := lift(node.Fn, cutoff, delta, depth+1)
			arg2 := lift(node.Arg, cutoff, delta, depth+1)
			if fn2 != node.Fn || arg2 != node.Arg {
				out = &App{Fn: fn2, Arg: arg2}
			}
		case *Lam:
			ty2 := lift(node.Type, cutoff, delta, depth+1)
			body2 := lift(node.Body, cutoff+1, delta, depth+1)
			if ty2 != node.Type || body2 != node.Body {
				out = &Lam{Name: node.Name, Type: ty2, Body: body2, Binder: node.Binder}
			}
		case *Forall:
			ty2 := lift(node.Type, cutoff, delta, depth+1)
			body2 := lift(node.Body, cutoff+1, delta, depth+1)
			if ty2 != node.Type || body2 != node.Body {
				out = &Forall{Name: node.Name, Type: ty2, Body: body2, Binder: node.Binder}
			}
		case *Let:
			ty2 := lift(node.Type, cutoff, delta, depth+1)
			val2 := lift(node.Value, cutoff, delta, depth+1)
			body2 := lift(node.Body, cutoff+1, delta, depth+1)
			if ty2 != node.Type || val2 != node.Value || body2 != node.Body {
				out = &Let{Name: node.Name, Type: ty2, Value: val2, Body: body2, NonDep: node.NonDep}
			}
		case *Proj:
			s2 := lift(node.Struct, cutoff, delta, depth+1)
			if s2 != node.Struct {
				out = &Proj{TypeName: node.TypeName, Index: node.Index, Struct: s2}
			}
		case *MData:
			in2 := lift(node.Inner, cutoff, delta, depth+1)
			if in2 != node.Inner {
				out = &MData{Data: node.Data, Inner: in2}
			}
		}
		liftMemo[lk] = out
		return out
	}

	var inst func(e Expr, offset, depth int) Expr
	inst = func(e Expr, offset, depth int) Expr {
		if e == nil || depth > maxExprDepth || visiting[e] {
			return e
		}
		if looseBVarRange(e, 0, rangeMemo, rangeVisit) <= offset {
			return e
		}
		k := substKey{node: e, offset: offset}
		if res, ok := memo[k]; ok {
			return res
		}
		visiting[e] = true
		defer delete(visiting, e)

		out := e
		switch node := e.(type) {
		case *BVar:
			if node.Index >= offset {
				rel := node.Index - offset
				if rel < n {
					idx := n - 1 - rel
					repl := args[idx]
					if offset > 0 && argLoose[idx] {
						repl = lift(repl, 0, offset, 0)
					}
					out = repl
				} else {
					out = &BVar{Index: node.Index - n}
				}
			}
		case *App:
			fn2 := inst(node.Fn, offset, depth+1)
			arg2 := inst(node.Arg, offset, depth+1)
			if fn2 != node.Fn || arg2 != node.Arg {
				out = &App{Fn: fn2, Arg: arg2}
			}
		case *Lam:
			ty2 := inst(node.Type, offset, depth+1)
			body2 := inst(node.Body, offset+1, depth+1)
			if ty2 != node.Type || body2 != node.Body {
				out = &Lam{Name: node.Name, Type: ty2, Body: body2, Binder: node.Binder}
			}
		case *Forall:
			ty2 := inst(node.Type, offset, depth+1)
			body2 := inst(node.Body, offset+1, depth+1)
			if ty2 != node.Type || body2 != node.Body {
				out = &Forall{Name: node.Name, Type: ty2, Body: body2, Binder: node.Binder}
			}
		case *Let:
			ty2 := inst(node.Type, offset, depth+1)
			val2 := inst(node.Value, offset, depth+1)
			body2 := inst(node.Body, offset+1, depth+1)
			if ty2 != node.Type || val2 != node.Value || body2 != node.Body {
				out = &Let{Name: node.Name, Type: ty2, Value: val2, Body: body2, NonDep: node.NonDep}
			}
		case *Proj:
			s2 := inst(node.Struct, offset, depth+1)
			if s2 != node.Struct {
				out = &Proj{TypeName: node.TypeName, Index: node.Index, Struct: s2}
			}
		case *MData:
			in2 := inst(node.Inner, offset, depth+1)
			if in2 != node.Inner {
				out = &MData{Data: node.Data, Inner: in2}
			}
		}
		memo[k] = out
		return out
	}

	return inst(body, 0, 0)
}

// Abstract replaces occurrences of free variables fvars[0..n-1] in body with
// bound variables BVar(n-1..0) shifted by enclosing binder depth, so that
// InstantiateRev(Abstract(body, xs...), fvars...) == body.
func Abstract(body Expr, fvars ...Name) Expr {
	if body == nil || len(fvars) == 0 {
		return body
	}
	fvarMemo := make(map[Expr]bool)
	fvarVisit := make(map[Expr]bool)
	if !hasFVars(body, 0, fvarMemo, fvarVisit) {
		return body
	}

	n := len(fvars)
	idxMap := make(map[string]int, n)
	for i, id := range fvars {
		idxMap[id.String()] = n - 1 - i
	}

	memo := make(map[substKey]Expr)
	visiting := make(map[Expr]bool)

	var abs func(e Expr, offset, depth int) Expr
	abs = func(e Expr, offset, depth int) Expr {
		if e == nil || depth > maxExprDepth || visiting[e] {
			return e
		}
		if !hasFVars(e, 0, fvarMemo, fvarVisit) {
			return e
		}
		k := substKey{node: e, offset: offset}
		if res, ok := memo[k]; ok {
			return res
		}
		visiting[e] = true
		defer delete(visiting, e)

		out := e
		switch node := e.(type) {
		case *FVar:
			if delta, ok := idxMap[node.ID.String()]; ok {
				out = &BVar{Index: offset + delta}
			}
		case *App:
			fn2 := abs(node.Fn, offset, depth+1)
			arg2 := abs(node.Arg, offset, depth+1)
			if fn2 != node.Fn || arg2 != node.Arg {
				out = &App{Fn: fn2, Arg: arg2}
			}
		case *Lam:
			ty2 := abs(node.Type, offset, depth+1)
			body2 := abs(node.Body, offset+1, depth+1)
			if ty2 != node.Type || body2 != node.Body {
				out = &Lam{Name: node.Name, Type: ty2, Body: body2, Binder: node.Binder}
			}
		case *Forall:
			ty2 := abs(node.Type, offset, depth+1)
			body2 := abs(node.Body, offset+1, depth+1)
			if ty2 != node.Type || body2 != node.Body {
				out = &Forall{Name: node.Name, Type: ty2, Body: body2, Binder: node.Binder}
			}
		case *Let:
			ty2 := abs(node.Type, offset, depth+1)
			val2 := abs(node.Value, offset, depth+1)
			body2 := abs(node.Body, offset+1, depth+1)
			if ty2 != node.Type || val2 != node.Value || body2 != node.Body {
				out = &Let{Name: node.Name, Type: ty2, Value: val2, Body: body2, NonDep: node.NonDep}
			}
		case *Proj:
			s2 := abs(node.Struct, offset, depth+1)
			if s2 != node.Struct {
				out = &Proj{TypeName: node.TypeName, Index: node.Index, Struct: s2}
			}
		case *MData:
			in2 := abs(node.Inner, offset, depth+1)
			if in2 != node.Inner {
				out = &MData{Data: node.Data, Inner: in2}
			}
		}
		memo[k] = out
		return out
	}

	return abs(body, 0, 0)
}

// ReplaceFVar replaces free variable id in e with repl, shifting any loose
// bound variables in repl by enclosing binder depth.
func ReplaceFVar(e Expr, id Name, repl Expr) Expr {
	if e == nil || repl == nil {
		return e
	}
	fvarMemo := make(map[Expr]bool)
	fvarVisit := make(map[Expr]bool)
	if !hasFVars(e, 0, fvarMemo, fvarVisit) {
		return e
	}
	replLoose := HasLooseBVars(repl)
	memo := make(map[substKey]Expr)
	liftMemo := make(map[liftKey]Expr)
	visiting := make(map[Expr]bool)
	rangeMemo := make(map[Expr]int)
	rangeVisit := make(map[Expr]bool)

	var lift func(cur Expr, cutoff, delta, depth int) Expr
	lift = func(cur Expr, cutoff, delta, depth int) Expr {
		if cur == nil || delta == 0 || depth > maxExprDepth || visiting[cur] {
			return cur
		}
		if looseBVarRange(cur, 0, rangeMemo, rangeVisit) <= cutoff {
			return cur
		}
		lk := liftKey{node: cur, cutoff: cutoff, delta: delta}
		if res, ok := liftMemo[lk]; ok {
			return res
		}
		visiting[cur] = true
		defer delete(visiting, cur)
		out := cur
		switch node := cur.(type) {
		case *BVar:
			if node.Index >= cutoff {
				out = &BVar{Index: node.Index + delta}
			}
		case *App:
			fn2 := lift(node.Fn, cutoff, delta, depth+1)
			arg2 := lift(node.Arg, cutoff, delta, depth+1)
			if fn2 != node.Fn || arg2 != node.Arg {
				out = &App{Fn: fn2, Arg: arg2}
			}
		case *Lam:
			ty2 := lift(node.Type, cutoff, delta, depth+1)
			body2 := lift(node.Body, cutoff+1, delta, depth+1)
			if ty2 != node.Type || body2 != node.Body {
				out = &Lam{Name: node.Name, Type: ty2, Body: body2, Binder: node.Binder}
			}
		case *Forall:
			ty2 := lift(node.Type, cutoff, delta, depth+1)
			body2 := lift(node.Body, cutoff+1, delta, depth+1)
			if ty2 != node.Type || body2 != node.Body {
				out = &Forall{Name: node.Name, Type: ty2, Body: body2, Binder: node.Binder}
			}
		case *Let:
			ty2 := lift(node.Type, cutoff, delta, depth+1)
			val2 := lift(node.Value, cutoff, delta, depth+1)
			body2 := lift(node.Body, cutoff+1, delta, depth+1)
			if ty2 != node.Type || val2 != node.Value || body2 != node.Body {
				out = &Let{Name: node.Name, Type: ty2, Value: val2, Body: body2, NonDep: node.NonDep}
			}
		case *Proj:
			s2 := lift(node.Struct, cutoff, delta, depth+1)
			if s2 != node.Struct {
				out = &Proj{TypeName: node.TypeName, Index: node.Index, Struct: s2}
			}
		case *MData:
			in2 := lift(node.Inner, cutoff, delta, depth+1)
			if in2 != node.Inner {
				out = &MData{Data: node.Data, Inner: in2}
			}
		}
		liftMemo[lk] = out
		return out
	}

	var rep func(cur Expr, offset, depth int) Expr
	rep = func(cur Expr, offset, depth int) Expr {
		if cur == nil || depth > maxExprDepth || visiting[cur] {
			return cur
		}
		if !hasFVars(cur, 0, fvarMemo, fvarVisit) {
			return cur
		}
		memoOffset := 0
		if replLoose {
			memoOffset = offset
		}
		k := substKey{node: cur, offset: memoOffset}
		if res, ok := memo[k]; ok {
			return res
		}
		visiting[cur] = true
		defer delete(visiting, cur)

		out := cur
		switch node := cur.(type) {
		case *FVar:
			if node.ID.Equal(id) {
				if offset > 0 && replLoose {
					out = lift(repl, 0, offset, 0)
				} else {
					out = repl
				}
			}
		case *App:
			fn2 := rep(node.Fn, offset, depth+1)
			arg2 := rep(node.Arg, offset, depth+1)
			if fn2 != node.Fn || arg2 != node.Arg {
				out = &App{Fn: fn2, Arg: arg2}
			}
		case *Lam:
			ty2 := rep(node.Type, offset, depth+1)
			body2 := rep(node.Body, offset+1, depth+1)
			if ty2 != node.Type || body2 != node.Body {
				out = &Lam{Name: node.Name, Type: ty2, Body: body2, Binder: node.Binder}
			}
		case *Forall:
			ty2 := rep(node.Type, offset, depth+1)
			body2 := rep(node.Body, offset+1, depth+1)
			if ty2 != node.Type || body2 != node.Body {
				out = &Forall{Name: node.Name, Type: ty2, Body: body2, Binder: node.Binder}
			}
		case *Let:
			ty2 := rep(node.Type, offset, depth+1)
			val2 := rep(node.Value, offset, depth+1)
			body2 := rep(node.Body, offset+1, depth+1)
			if ty2 != node.Type || val2 != node.Value || body2 != node.Body {
				out = &Let{Name: node.Name, Type: ty2, Value: val2, Body: body2, NonDep: node.NonDep}
			}
		case *Proj:
			s2 := rep(node.Struct, offset, depth+1)
			if s2 != node.Struct {
				out = &Proj{TypeName: node.TypeName, Index: node.Index, Struct: s2}
			}
		case *MData:
			in2 := rep(node.Inner, offset, depth+1)
			if in2 != node.Inner {
				out = &MData{Data: node.Data, Inner: in2}
			}
		}
		memo[k] = out
		return out
	}

	return rep(e, 0, 0)
}

// InstantiateLevelParams substitutes universe parameter names params[i] with
// levels[i] across all [Sort] and [Const] nodes in e.
func InstantiateLevelParams(e Expr, params []Name, levels []Level) Expr {
	if e == nil || len(params) == 0 || len(levels) == 0 {
		return e
	}
	return Transform(e, func(cur Expr) (Expr, bool) {
		switch node := cur.(type) {
		case *Sort:
			l := node.Level.Subst(params, levels)
			if l.Equal(node.Level) {
				return cur, true
			}
			return &Sort{Level: l}, true
		case *Const:
			var next []Level
			for i, old := range node.Levels {
				l := old.Subst(params, levels)
				if next == nil && !l.Equal(old) {
					next = make([]Level, len(node.Levels))
					copy(next[:i], node.Levels[:i])
				}
				if next != nil {
					next[i] = l
				}
			}
			if next == nil {
				return cur, true
			}
			return &Const{Name: node.Name, Levels: next}, true
		default:
			return nil, false
		}
	})
}

// StripMData removes all [MData] wrappers from e, preserving DAG sharing.
func StripMData(e Expr) Expr {
	if e == nil {
		return nil
	}
	memo := make(map[Expr]Expr)
	visiting := make(map[Expr]bool)
	var strip func(cur Expr, depth int) Expr
	strip = func(cur Expr, depth int) Expr {
		if cur == nil || depth > maxExprDepth || visiting[cur] {
			return cur
		}
		if res, ok := memo[cur]; ok {
			return res
		}
		visiting[cur] = true
		defer delete(visiting, cur)

		out := cur
		switch node := cur.(type) {
		case *MData:
			out = strip(node.Inner, depth+1)
		case *App:
			fn2 := strip(node.Fn, depth+1)
			arg2 := strip(node.Arg, depth+1)
			if fn2 != node.Fn || arg2 != node.Arg {
				out = &App{Fn: fn2, Arg: arg2}
			}
		case *Lam:
			ty2 := strip(node.Type, depth+1)
			body2 := strip(node.Body, depth+1)
			if ty2 != node.Type || body2 != node.Body {
				out = &Lam{Name: node.Name, Type: ty2, Body: body2, Binder: node.Binder}
			}
		case *Forall:
			ty2 := strip(node.Type, depth+1)
			body2 := strip(node.Body, depth+1)
			if ty2 != node.Type || body2 != node.Body {
				out = &Forall{Name: node.Name, Type: ty2, Body: body2, Binder: node.Binder}
			}
		case *Let:
			ty2 := strip(node.Type, depth+1)
			val2 := strip(node.Value, depth+1)
			body2 := strip(node.Body, depth+1)
			if ty2 != node.Type || val2 != node.Value || body2 != node.Body {
				out = &Let{Name: node.Name, Type: ty2, Value: val2, Body: body2, NonDep: node.NonDep}
			}
		case *Proj:
			s2 := strip(node.Struct, depth+1)
			if s2 != node.Struct {
				out = &Proj{TypeName: node.TypeName, Index: node.Index, Struct: s2}
			}
		}
		memo[cur] = out
		return out
	}
	return strip(e, 0)
}
