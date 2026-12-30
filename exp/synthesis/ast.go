package synthesis

import (
	"fmt"
	"slices"
	"strings"

	"github.com/tmc/golean/expr"
)

// ToAST converts a closed postorder synthesis [Expr] DAG into a binder-aware
// [expr.Expr], resolving universe parameter indices against params while
// preserving DAG sharing.
func (e Expr) ToAST(params []string) (expr.Expr, error) {
	if len(e) == 0 {
		return nil, fmt.Errorf("synthesis to ast: empty expression")
	}
	paramNames := make([]expr.Name, len(params))
	for i, p := range params {
		name, err := expr.ParseName(p)
		if err != nil {
			return nil, fmt.Errorf("synthesis to ast: universe param %d: %w", i, err)
		}
		if name.IsAnonymous() {
			return nil, fmt.Errorf("synthesis to ast: anonymous universe param %d", i)
		}
		paramNames[i] = name
	}

	nodes := make([]expr.Expr, len(e))
	for i, n := range e {
		if !n.valid(len(params)) {
			return nil, fmt.Errorf("synthesis to ast: invalid %q node %d", n.Kind, i)
		}
		for _, child := range n.Args {
			if child < 0 || child >= i {
				return nil, fmt.Errorf("synthesis to ast: node %d has non-prior child %d", i, child)
			}
		}
		var (
			cur expr.Expr
			err error
		)
		switch n.Kind {
		case "bvar":
			cur = expr.NewBVar(n.Index)
		case "sort":
			lvl, lerr := levelToAST(n.Levels[0], paramNames, 0)
			if lerr != nil {
				return nil, fmt.Errorf("synthesis to ast: node %d: %w", i, lerr)
			}
			cur = expr.NewSort(lvl)
		case "const":
			levels := make([]expr.Level, len(n.Levels))
			for j, l := range n.Levels {
				levels[j], err = levelToAST(l, paramNames, 0)
				if err != nil {
					return nil, fmt.Errorf("synthesis to ast: node %d level %d: %w", i, j, err)
				}
			}
			cur = expr.NewConst(componentsToName(n.Name), levels...)
		case "app":
			cur = expr.NewApp(nodes[n.Args[0]], nodes[n.Args[1]])
		case "lambda":
			bi, berr := binderToAST(n.Binder)
			if berr != nil {
				return nil, fmt.Errorf("synthesis to ast: node %d: %w", i, berr)
			}
			cur = expr.NewLam(hintToName(n.Hint), nodes[n.Args[0]], nodes[n.Args[1]], bi)
		case "forall":
			bi, berr := binderToAST(n.Binder)
			if berr != nil {
				return nil, fmt.Errorf("synthesis to ast: node %d: %w", i, berr)
			}
			cur = expr.NewForall(hintToName(n.Hint), nodes[n.Args[0]], nodes[n.Args[1]], bi)
		case "let":
			cur = expr.NewLet(hintToName(n.Hint), nodes[n.Args[0]], nodes[n.Args[1]], nodes[n.Args[2]], n.NonDep)
		case "nat":
			cur, err = expr.NatLit(n.Literal)
			if err != nil {
				return nil, fmt.Errorf("synthesis to ast: node %d: %w", i, err)
			}
		case "string":
			cur, err = expr.StrLit(n.Literal)
			if err != nil {
				return nil, fmt.Errorf("synthesis to ast: node %d: %w", i, err)
			}
		case "proj":
			cur = expr.NewProj(componentsToName(n.Name), n.Index, nodes[n.Args[0]])
		default:
			return nil, fmt.Errorf("synthesis to ast: unsupported node kind %q at %d", n.Kind, i)
		}
		nodes[i] = cur
	}
	return nodes[len(nodes)-1], nil
}

// FromAST converts a binder-aware [expr.Expr] into a postorder synthesis [Expr]
// DAG and universe parameter list, preserving DAG sharing via pointer
// memoization. It strips [expr.MData] wrappers and explicitly rejects
// [expr.FVar], [expr.MVar], and universe metavariables.
func FromAST(e expr.Expr, params []expr.Name) (Expr, []string, error) {
	if e == nil {
		return nil, nil, fmt.Errorf("synthesis from ast: nil expression")
	}
	paramIndex := make(map[string]int, len(params))
	var paramStrs []string
	if len(params) > 0 {
		paramStrs = make([]string, len(params))
	}
	for i, p := range params {
		if p.IsAnonymous() {
			return nil, nil, fmt.Errorf("synthesis from ast: anonymous universe param %d", i)
		}
		s := p.String()
		if _, dup := paramIndex[s]; dup {
			return nil, nil, fmt.Errorf("synthesis from ast: duplicate universe param %s", s)
		}
		paramIndex[s] = i
		paramStrs[i] = s
	}

	var out Expr
	memo := make(map[expr.Expr]int)
	visiting := make(map[expr.Expr]bool)

	var visit func(cur expr.Expr, depth int) (int, error)
	visit = func(cur expr.Expr, depth int) (int, error) {
		if cur == nil {
			return 0, fmt.Errorf("synthesis from ast: nil subexpression")
		}
		if depth > 1<<16 {
			return 0, fmt.Errorf("synthesis from ast: expression depth limit exceeded")
		}
		if idx, ok := memo[cur]; ok {
			return idx, nil
		}
		if visiting[cur] {
			return 0, fmt.Errorf("synthesis from ast: cycle in expression DAG")
		}
		visiting[cur] = true
		defer delete(visiting, cur)

		if m, ok := cur.(*expr.MData); ok {
			idx, err := visit(m.Inner, depth+1)
			if err != nil {
				return 0, err
			}
			memo[cur] = idx
			return idx, nil
		}

		var node Node
		switch n := cur.(type) {
		case *expr.BVar:
			if n.Index < 0 {
				return 0, fmt.Errorf("synthesis from ast: negative bvar index %d", n.Index)
			}
			node = Node{Kind: "bvar", Index: n.Index}

		case *expr.FVar:
			return 0, fmt.Errorf("synthesis from ast: free variable %s not allowed", n.ID)

		case *expr.MVar:
			return 0, fmt.Errorf("synthesis from ast: metavariable %s not allowed", n.ID)

		case *expr.Sort:
			lvl, err := levelFromAST(n.Level, paramIndex, 0)
			if err != nil {
				return 0, err
			}
			node = Node{Kind: "sort", Levels: []Level{lvl}}

		case *expr.Const:
			if n.Name.IsAnonymous() {
				return 0, fmt.Errorf("synthesis from ast: anonymous constant name")
			}
			levels := make([]Level, len(n.Levels))
			for i, l := range n.Levels {
				var err error
				levels[i], err = levelFromAST(l, paramIndex, 0)
				if err != nil {
					return 0, err
				}
			}
			node = Node{
				Kind:   "const",
				Name:   nameToComponents(n.Name),
				Levels: levels,
			}

		case *expr.App:
			fnIdx, err := visit(n.Fn, depth+1)
			if err != nil {
				return 0, err
			}
			argIdx, err := visit(n.Arg, depth+1)
			if err != nil {
				return 0, err
			}
			node = Node{Kind: "app", Args: []int{fnIdx, argIdx}}

		case *expr.Lam:
			tyIdx, err := visit(n.Type, depth+1)
			if err != nil {
				return 0, err
			}
			bodyIdx, err := visit(n.Body, depth+1)
			if err != nil {
				return 0, err
			}
			bi, err := binderFromAST(n.Binder)
			if err != nil {
				return 0, err
			}
			node = Node{
				Kind:   "lambda",
				Binder: bi,
				Hint:   nameToHint(n.Name),
				Args:   []int{tyIdx, bodyIdx},
			}

		case *expr.Forall:
			tyIdx, err := visit(n.Type, depth+1)
			if err != nil {
				return 0, err
			}
			bodyIdx, err := visit(n.Body, depth+1)
			if err != nil {
				return 0, err
			}
			bi, err := binderFromAST(n.Binder)
			if err != nil {
				return 0, err
			}
			node = Node{
				Kind:   "forall",
				Binder: bi,
				Hint:   nameToHint(n.Name),
				Args:   []int{tyIdx, bodyIdx},
			}

		case *expr.Let:
			tyIdx, err := visit(n.Type, depth+1)
			if err != nil {
				return 0, err
			}
			valIdx, err := visit(n.Value, depth+1)
			if err != nil {
				return 0, err
			}
			bodyIdx, err := visit(n.Body, depth+1)
			if err != nil {
				return 0, err
			}
			node = Node{
				Kind:   "let",
				Hint:   nameToHint(n.Name),
				NonDep: n.NonDep,
				Args:   []int{tyIdx, valIdx, bodyIdx},
			}

		case *expr.Lit:
			if n.Kind == expr.LitNat {
				if !decimal(n.Nat) {
					return 0, fmt.Errorf("synthesis from ast: invalid nat literal %q", n.Nat)
				}
				node = Node{Kind: "nat", Literal: n.Nat}
			} else if n.Kind == expr.LitString {
				node = Node{Kind: "string", Literal: n.Str}
			} else {
				return 0, fmt.Errorf("synthesis from ast: unsupported literal kind %d", n.Kind)
			}

		case *expr.Proj:
			if n.TypeName.IsAnonymous() {
				return 0, fmt.Errorf("synthesis from ast: anonymous proj type name")
			}
			if n.Index < 0 {
				return 0, fmt.Errorf("synthesis from ast: negative proj index %d", n.Index)
			}
			sIdx, err := visit(n.Struct, depth+1)
			if err != nil {
				return 0, err
			}
			node = Node{
				Kind:  "proj",
				Name:  nameToComponents(n.TypeName),
				Index: n.Index,
				Args:  []int{sIdx},
			}

		default:
			return 0, fmt.Errorf("synthesis from ast: unsupported node %T", cur)
		}

		idx := len(out)
		out = append(out, node)
		memo[cur] = idx
		return idx, nil
	}

	if _, err := visit(e, 0); err != nil {
		return nil, nil, err
	}
	return out, paramStrs, nil
}

func componentsToName(cs []Component) expr.Name {
	out := make(expr.Name, len(cs))
	for i, c := range cs {
		out[i] = expr.Component{Text: c.Text, Numeric: c.Numeric}
	}
	return out
}

func nameToComponents(n expr.Name) []Component {
	out := make([]Component, len(n))
	for i, c := range n {
		out[i] = Component{Text: c.Text, Numeric: c.Numeric}
	}
	return out
}

func hintToName(hint string) expr.Name {
	if hint == "" {
		return nil
	}
	n, err := expr.ParseName(hint)
	if err != nil {
		return expr.StrName(hint)
	}
	return n
}

func nameToHint(n expr.Name) string {
	if n.IsAnonymous() {
		return ""
	}
	return n.String()
}

func binderToAST(b string) (expr.BinderInfo, error) {
	switch b {
	case "default":
		return expr.BinderDefault, nil
	case "implicit":
		return expr.BinderImplicit, nil
	case "strictImplicit":
		return expr.BinderStrictImplicit, nil
	case "instImplicit":
		return expr.BinderInstImplicit, nil
	default:
		return 0, fmt.Errorf("unknown binder %q", b)
	}
}

func binderFromAST(b expr.BinderInfo) (string, error) {
	switch b {
	case expr.BinderDefault:
		return "default", nil
	case expr.BinderImplicit:
		return "implicit", nil
	case expr.BinderStrictImplicit:
		return "strictImplicit", nil
	case expr.BinderInstImplicit:
		return "instImplicit", nil
	default:
		return "", fmt.Errorf("unknown binder info %d", b)
	}
}

func levelToAST(l Level, params []expr.Name, depth int) (expr.Level, error) {
	if depth > 512 {
		return expr.Level{}, fmt.Errorf("level depth limit exceeded")
	}
	switch l.Kind {
	case "zero":
		return expr.Zero(), nil
	case "param":
		if l.Index < 0 || l.Index >= len(params) {
			return expr.Level{}, fmt.Errorf("universe parameter index %d out of range [0,%d)", l.Index, len(params))
		}
		return expr.Param(slices.Clone(params[l.Index])), nil
	case "succ":
		if len(l.Args) != 1 {
			return expr.Level{}, fmt.Errorf("succ expects 1 arg")
		}
		a, err := levelToAST(l.Args[0], params, depth+1)
		if err != nil {
			return expr.Level{}, err
		}
		return expr.Succ(a), nil
	case "max":
		if len(l.Args) != 2 {
			return expr.Level{}, fmt.Errorf("max expects 2 args")
		}
		a, err := levelToAST(l.Args[0], params, depth+1)
		if err != nil {
			return expr.Level{}, err
		}
		b, err := levelToAST(l.Args[1], params, depth+1)
		if err != nil {
			return expr.Level{}, err
		}
		return expr.Max(a, b), nil
	case "imax":
		if len(l.Args) != 2 {
			return expr.Level{}, fmt.Errorf("imax expects 2 args")
		}
		a, err := levelToAST(l.Args[0], params, depth+1)
		if err != nil {
			return expr.Level{}, err
		}
		b, err := levelToAST(l.Args[1], params, depth+1)
		if err != nil {
			return expr.Level{}, err
		}
		return expr.IMax(a, b), nil
	default:
		return expr.Level{}, fmt.Errorf("unsupported synthesis level kind %q", strings.TrimSpace(l.Kind))
	}
}

func levelFromAST(l expr.Level, paramIndex map[string]int, depth int) (Level, error) {
	if depth > 512 {
		return Level{}, fmt.Errorf("synthesis from ast: level depth limit exceeded")
	}
	switch l.Kind {
	case expr.LevelZero:
		return Level{Kind: "zero"}, nil
	case expr.LevelParam:
		idx, ok := paramIndex[l.Name.String()]
		if !ok {
			return Level{}, fmt.Errorf("synthesis from ast: undeclared universe parameter %s", l.Name)
		}
		return Level{Kind: "param", Index: idx}, nil
	case expr.LevelSucc:
		if len(l.Args) != 1 {
			return Level{}, fmt.Errorf("synthesis from ast: invalid succ level")
		}
		a, err := levelFromAST(l.Args[0], paramIndex, depth+1)
		if err != nil {
			return Level{}, err
		}
		return Level{Kind: "succ", Args: []Level{a}}, nil
	case expr.LevelMax:
		if len(l.Args) != 2 {
			return Level{}, fmt.Errorf("synthesis from ast: invalid max level")
		}
		a, err := levelFromAST(l.Args[0], paramIndex, depth+1)
		if err != nil {
			return Level{}, err
		}
		b, err := levelFromAST(l.Args[1], paramIndex, depth+1)
		if err != nil {
			return Level{}, err
		}
		return Level{Kind: "max", Args: []Level{a, b}}, nil
	case expr.LevelIMax:
		if len(l.Args) != 2 {
			return Level{}, fmt.Errorf("synthesis from ast: invalid imax level")
		}
		a, err := levelFromAST(l.Args[0], paramIndex, depth+1)
		if err != nil {
			return Level{}, err
		}
		b, err := levelFromAST(l.Args[1], paramIndex, depth+1)
		if err != nil {
			return Level{}, err
		}
		return Level{Kind: "imax", Args: []Level{a, b}}, nil
	case expr.LevelMVar:
		return Level{}, fmt.Errorf("synthesis from ast: universe metavariable %s not allowed", l.Name)
	default:
		return Level{}, fmt.Errorf("synthesis from ast: unsupported level kind %d", l.Kind)
	}
}
