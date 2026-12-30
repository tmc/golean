package proofworker

import (
	"fmt"
	"slices"
	"strings"
	"unicode/utf8"

	"github.com/tmc/golean/expr"
)

// Component is one segment of a Lean name in the worker wire protocol.
type Component struct {
	Text    string `json:"text"`
	Numeric bool   `json:"numeric,omitempty"`
}

// Level is a universe level node in the worker wire protocol.
type Level struct {
	Kind  string  `json:"kind"`
	Index int     `json:"index,omitempty"`
	Args  []Level `json:"args,omitempty"`
}

// Node is one postorder DAG node in the worker wire protocol.
type Node struct {
	Kind    string      `json:"kind"`
	Args    []int       `json:"args,omitempty"`
	Name    []Component `json:"name,omitempty"`
	Index   int         `json:"index,omitempty"`
	Levels  []Level     `json:"levels,omitempty"`
	Binder  string      `json:"binder,omitempty"`
	Hint    string      `json:"hint,omitempty"`
	NonDep  bool        `json:"nonDep,omitempty"`
	Literal string      `json:"literal,omitempty"`
}

// Expr is a postorder expression DAG in the worker wire protocol.
type Expr []Node

// Diagnostic is a Lean diagnostic message returned by the worker.
type Diagnostic struct {
	File      string `json:"file,omitempty"`
	Line      int    `json:"line,omitempty"`
	Column    int    `json:"column,omitempty"`
	EndLine   int    `json:"endLine,omitempty"`
	EndColumn int    `json:"endColumn,omitempty"`
	Severity  string `json:"severity"`
	Message   string `json:"message"`
}

// OptionKV encodes a Lean option key-value pair for worker initialization.
type OptionKV struct {
	Key   string `json:"key"`
	Value string `json:"value"`
}

// NameFromComponents converts wire components into an [expr.Name].
func NameFromComponents(cs []Component) (expr.Name, error) {
	if len(cs) == 0 {
		return nil, nil
	}
	out := make(expr.Name, len(cs))
	for i, c := range cs {
		if !utf8.ValidString(c.Text) {
			return nil, fmt.Errorf("invalid utf-8 in name component %d", i)
		}
		if c.Numeric && !isDecimal(c.Text) {
			return nil, fmt.Errorf("invalid numeric component %q", c.Text)
		}
		out[i] = expr.Component{Text: c.Text, Numeric: c.Numeric}
	}
	return out, nil
}

// NameToComponents converts an [expr.Name] into wire components.
func NameToComponents(n expr.Name) ([]Component, error) {
	if n.IsAnonymous() {
		return nil, fmt.Errorf("anonymous name")
	}
	out := make([]Component, len(n))
	for i, c := range n {
		if !utf8.ValidString(c.Text) {
			return nil, fmt.Errorf("invalid utf-8 in name component %d", i)
		}
		if c.Numeric && !isDecimal(c.Text) {
			return nil, fmt.Errorf("invalid numeric component %q", c.Text)
		}
		out[i] = Component{Text: c.Text, Numeric: c.Numeric}
	}
	return out, nil
}

// NamesFromComponents converts a slice of wire component lists into [expr.Name]s.
func NamesFromComponents(css [][]Component) ([]expr.Name, error) {
	if len(css) == 0 {
		return nil, nil
	}
	out := make([]expr.Name, len(css))
	for i, cs := range css {
		n, err := NameFromComponents(cs)
		if err != nil {
			return nil, fmt.Errorf("level param %d: %w", i, err)
		}
		if n.IsAnonymous() {
			return nil, fmt.Errorf("level param %d: anonymous name", i)
		}
		out[i] = n
	}
	return out, nil
}

// NamesToComponents converts a slice of [expr.Name]s into wire component lists.
func NamesToComponents(ns []expr.Name) ([][]Component, error) {
	if len(ns) == 0 {
		return [][]Component{}, nil
	}
	out := make([][]Component, len(ns))
	for i, n := range ns {
		cs, err := NameToComponents(n)
		if err != nil {
			return nil, fmt.Errorf("level param %d: %w", i, err)
		}
		out[i] = cs
	}
	return out, nil
}

// ValidateClosedExpr verifies that e is non-nil, closed (no loose BVar, FVar,
// or MVar), cycle-free, and uses only universe parameters declared in params.
func ValidateClosedExpr(e expr.Expr, params []expr.Name) error {
	if e == nil {
		return fmt.Errorf("nil expression")
	}
	if expr.HasLooseBVars(e) {
		return fmt.Errorf("expression has loose bound variables")
	}
	if expr.HasFVars(e) {
		return fmt.Errorf("expression has free variables")
	}
	if expr.HasMVars(e) {
		return fmt.Errorf("expression has metavariables")
	}
	paramSet := make(map[string]struct{}, len(params))
	for i, p := range params {
		if p.IsAnonymous() {
			return fmt.Errorf("anonymous level parameter %d", i)
		}
		k := p.String()
		if _, dup := paramSet[k]; dup {
			return fmt.Errorf("duplicate level parameter %s", k)
		}
		paramSet[k] = struct{}{}
	}
	var bad error
	expr.Inspect(e, func(cur expr.Expr) bool {
		if bad != nil {
			return false
		}
		switch n := cur.(type) {
		case *expr.Sort:
			bad = checkLevelParams(n.Level, paramSet, 0)
		case *expr.Const:
			if n.Name.IsAnonymous() {
				bad = fmt.Errorf("anonymous constant name")
				return false
			}
			for _, l := range n.Levels {
				if err := checkLevelParams(l, paramSet, 0); err != nil {
					bad = err
					return false
				}
			}
		}
		return bad == nil
	})
	return bad
}

func checkLevelParams(l expr.Level, paramSet map[string]struct{}, depth int) error {
	if depth > 512 {
		return fmt.Errorf("level depth limit exceeded")
	}
	switch l.Kind {
	case expr.LevelZero:
		return nil
	case expr.LevelSucc:
		if len(l.Args) != 1 {
			return fmt.Errorf("succ level expects 1 arg")
		}
		return checkLevelParams(l.Args[0], paramSet, depth+1)
	case expr.LevelMax, expr.LevelIMax:
		if len(l.Args) != 2 {
			return fmt.Errorf("level expects 2 args")
		}
		if err := checkLevelParams(l.Args[0], paramSet, depth+1); err != nil {
			return err
		}
		return checkLevelParams(l.Args[1], paramSet, depth+1)
	case expr.LevelParam:
		if l.Name.IsAnonymous() {
			return fmt.Errorf("anonymous level parameter")
		}
		if _, ok := paramSet[l.Name.String()]; !ok {
			return fmt.Errorf("undeclared level parameter %s", l.Name)
		}
		return nil
	case expr.LevelMVar:
		return fmt.Errorf("unexpected level metavariable %s", l.Name)
	default:
		return fmt.Errorf("invalid level kind %d", l.Kind)
	}
}

// ExprFromAST encodes a closed [expr.Expr] into a wire [Expr] DAG.
func ExprFromAST(e expr.Expr, params []expr.Name) (Expr, error) {
	if err := ValidateClosedExpr(e, params); err != nil {
		return nil, err
	}
	paramIndex := make(map[string]int, len(params))
	for i, p := range params {
		paramIndex[p.String()] = i
	}

	var out Expr
	memo := make(map[expr.Expr]int)
	visiting := make(map[expr.Expr]bool)

	var visit func(cur expr.Expr, depth int) (int, error)
	visit = func(cur expr.Expr, depth int) (int, error) {
		if cur == nil {
			return 0, fmt.Errorf("nil subexpression")
		}
		if depth > 1<<16 {
			return 0, fmt.Errorf("expression depth limit exceeded")
		}
		if idx, ok := memo[cur]; ok {
			return idx, nil
		}
		if visiting[cur] {
			return 0, fmt.Errorf("cycle in expression DAG")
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
				return 0, fmt.Errorf("negative bvar index %d", n.Index)
			}
			node = Node{Kind: "bvar", Index: n.Index}
		case *expr.FVar:
			return 0, fmt.Errorf("free variable %s not allowed", n.ID)
		case *expr.MVar:
			return 0, fmt.Errorf("metavariable %s not allowed", n.ID)
		case *expr.Sort:
			lvl, err := levelFromAST(n.Level, paramIndex, 0)
			if err != nil {
				return 0, err
			}
			node = Node{Kind: "sort", Levels: []Level{lvl}}
		case *expr.Const:
			cs, err := NameToComponents(n.Name)
			if err != nil {
				return 0, err
			}
			lvls := make([]Level, len(n.Levels))
			for i, l := range n.Levels {
				lvls[i], err = levelFromAST(l, paramIndex, 0)
				if err != nil {
					return 0, err
				}
			}
			node = Node{Kind: "const", Name: cs, Levels: lvls}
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
			node = Node{Kind: "lambda", Binder: bi, Hint: hintFromName(n.Name), Args: []int{tyIdx, bodyIdx}}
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
			node = Node{Kind: "forall", Binder: bi, Hint: hintFromName(n.Name), Args: []int{tyIdx, bodyIdx}}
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
			node = Node{Kind: "let", Hint: hintFromName(n.Name), NonDep: n.NonDep, Args: []int{tyIdx, valIdx, bodyIdx}}
		case *expr.Lit:
			if n.Kind == expr.LitNat {
				if !isDecimal(n.Nat) {
					return 0, fmt.Errorf("invalid nat literal %q", n.Nat)
				}
				node = Node{Kind: "nat", Literal: n.Nat}
			} else if n.Kind == expr.LitString {
				node = Node{Kind: "string", Literal: n.Str}
			} else {
				return 0, fmt.Errorf("unsupported literal kind %d", n.Kind)
			}
		case *expr.Proj:
			cs, err := NameToComponents(n.TypeName)
			if err != nil {
				return 0, err
			}
			if n.Index < 0 {
				return 0, fmt.Errorf("negative proj index %d", n.Index)
			}
			sIdx, err := visit(n.Struct, depth+1)
			if err != nil {
				return 0, err
			}
			node = Node{Kind: "proj", Name: cs, Index: n.Index, Args: []int{sIdx}}
		default:
			return 0, fmt.Errorf("unsupported expr node %T", cur)
		}

		idx := len(out)
		out = append(out, node)
		memo[cur] = idx
		return idx, nil
	}

	if _, err := visit(e, 0); err != nil {
		return nil, err
	}
	return out, nil
}

// ToAST decodes a wire [Expr] DAG into an [expr.Expr], preserving DAG sharing.
func (e Expr) ToAST(params []expr.Name) (expr.Expr, error) {
	if len(e) == 0 {
		return nil, fmt.Errorf("empty expression")
	}
	nodes := make([]expr.Expr, len(e))
	for i, n := range e {
		for _, child := range n.Args {
			if child < 0 || child >= i {
				return nil, fmt.Errorf("node %d has non-prior child %d", i, child)
			}
		}
		var (
			cur expr.Expr
			err error
		)
		switch n.Kind {
		case "bvar":
			if len(n.Args) != 0 || n.Index < 0 {
				return nil, fmt.Errorf("invalid bvar node %d", i)
			}
			cur = expr.NewBVar(n.Index)
		case "sort":
			if len(n.Args) != 0 || len(n.Levels) != 1 {
				return nil, fmt.Errorf("invalid sort node %d", i)
			}
			lvl, lerr := levelToAST(n.Levels[0], params, 0)
			if lerr != nil {
				return nil, fmt.Errorf("node %d: %w", i, lerr)
			}
			cur = expr.NewSort(lvl)
		case "const":
			if len(n.Args) != 0 {
				return nil, fmt.Errorf("invalid const node %d", i)
			}
			cname, nerr := NameFromComponents(n.Name)
			if nerr != nil || cname.IsAnonymous() {
				return nil, fmt.Errorf("invalid const name at node %d", i)
			}
			lvls := make([]expr.Level, len(n.Levels))
			for j, l := range n.Levels {
				lvls[j], err = levelToAST(l, params, 0)
				if err != nil {
					return nil, fmt.Errorf("node %d level %d: %w", i, j, err)
				}
			}
			cur = expr.NewConst(cname, lvls...)
		case "app":
			if len(n.Args) != 2 {
				return nil, fmt.Errorf("invalid app node %d", i)
			}
			cur = expr.NewApp(nodes[n.Args[0]], nodes[n.Args[1]])
		case "lambda":
			if len(n.Args) != 2 {
				return nil, fmt.Errorf("invalid lambda node %d", i)
			}
			bi, berr := binderToAST(n.Binder)
			if berr != nil {
				return nil, fmt.Errorf("node %d: %w", i, berr)
			}
			cur = expr.NewLam(nameFromHint(n.Hint), nodes[n.Args[0]], nodes[n.Args[1]], bi)
		case "forall":
			if len(n.Args) != 2 {
				return nil, fmt.Errorf("invalid forall node %d", i)
			}
			bi, berr := binderToAST(n.Binder)
			if berr != nil {
				return nil, fmt.Errorf("node %d: %w", i, berr)
			}
			cur = expr.NewForall(nameFromHint(n.Hint), nodes[n.Args[0]], nodes[n.Args[1]], bi)
		case "let":
			if len(n.Args) != 3 {
				return nil, fmt.Errorf("invalid let node %d", i)
			}
			cur = expr.NewLet(nameFromHint(n.Hint), nodes[n.Args[0]], nodes[n.Args[1]], nodes[n.Args[2]], n.NonDep)
		case "nat":
			if len(n.Args) != 0 {
				return nil, fmt.Errorf("invalid nat node %d", i)
			}
			cur, err = expr.NatLit(n.Literal)
			if err != nil {
				return nil, fmt.Errorf("node %d: %w", i, err)
			}
		case "string":
			if len(n.Args) != 0 {
				return nil, fmt.Errorf("invalid string node %d", i)
			}
			cur, err = expr.StrLit(n.Literal)
			if err != nil {
				return nil, fmt.Errorf("node %d: %w", i, err)
			}
		case "proj":
			if len(n.Args) != 1 || n.Index < 0 {
				return nil, fmt.Errorf("invalid proj node %d", i)
			}
			pname, nerr := NameFromComponents(n.Name)
			if nerr != nil || pname.IsAnonymous() {
				return nil, fmt.Errorf("invalid proj type name at node %d", i)
			}
			cur = expr.NewProj(pname, n.Index, nodes[n.Args[0]])
		default:
			return nil, fmt.Errorf("unsupported wire node kind %q at %d", n.Kind, i)
		}
		nodes[i] = cur
	}
	return nodes[len(nodes)-1], nil
}

// DeclToWire encodes a validated [expr.Decl] into a worker request payload.
func DeclToWire(decl expr.Decl) (map[string]any, error) {
	if decl == nil {
		return nil, fmt.Errorf("nil declaration")
	}
	if err := decl.Validate(); err != nil {
		return nil, err
	}
	nameCS, err := NameToComponents(decl.DeclName())
	if err != nil {
		return nil, err
	}
	lps := decl.LevelParams()
	lpCS, err := NamesToComponents(lps)
	if err != nil {
		return nil, err
	}
	tyWire, err := ExprFromAST(decl.DeclType(), lps)
	if err != nil {
		return nil, err
	}
	m := map[string]any{
		"name":        nameCS,
		"levelParams": lpCS,
		"type":        tyWire,
	}
	switch d := decl.(type) {
	case *expr.AxiomDecl:
		m["kind"] = "axiom"
		m["unsafe"] = d.Unsafe
	case *expr.DefDecl:
		valWire, err := ExprFromAST(d.Value, lps)
		if err != nil {
			return nil, err
		}
		m["kind"] = "def"
		m["value"] = valWire
		switch d.Safety {
		case expr.SafetyUnsafe:
			m["safety"] = "unsafe"
		case expr.SafetyPartial:
			m["safety"] = "partial"
		default:
			m["safety"] = "safe"
		}
	case *expr.TheoremDecl:
		valWire, err := ExprFromAST(d.Value, lps)
		if err != nil {
			return nil, err
		}
		m["kind"] = "theorem"
		m["value"] = valWire
	case *expr.OpaqueDecl:
		valWire, err := ExprFromAST(d.Value, lps)
		if err != nil {
			return nil, err
		}
		m["kind"] = "opaque"
		m["value"] = valWire
		m["unsafe"] = d.Unsafe
	default:
		return nil, fmt.Errorf("unsupported declaration type %T", decl)
	}
	return m, nil
}

func isDecimal(s string) bool {
	return s != "" && (s == "0" || s[0] != '0') && strings.Trim(s, "0123456789") == ""
}

func hintFromName(n expr.Name) string {
	if n.IsAnonymous() {
		return ""
	}
	return n.String()
}

func nameFromHint(hint string) expr.Name {
	if hint == "" || hint == "[anonymous]" {
		return nil
	}
	n, err := expr.ParseName(hint)
	if err != nil {
		return expr.StrName(hint)
	}
	return n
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

func levelFromAST(l expr.Level, paramIndex map[string]int, depth int) (Level, error) {
	if depth > 512 {
		return Level{}, fmt.Errorf("level depth limit exceeded")
	}
	switch l.Kind {
	case expr.LevelZero:
		return Level{Kind: "zero"}, nil
	case expr.LevelParam:
		idx, ok := paramIndex[l.Name.String()]
		if !ok {
			return Level{}, fmt.Errorf("undeclared universe parameter %s", l.Name)
		}
		return Level{Kind: "param", Index: idx}, nil
	case expr.LevelSucc:
		if len(l.Args) != 1 {
			return Level{}, fmt.Errorf("invalid succ level")
		}
		a, err := levelFromAST(l.Args[0], paramIndex, depth+1)
		if err != nil {
			return Level{}, err
		}
		return Level{Kind: "succ", Args: []Level{a}}, nil
	case expr.LevelMax:
		if len(l.Args) != 2 {
			return Level{}, fmt.Errorf("invalid max level")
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
			return Level{}, fmt.Errorf("invalid imax level")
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
		return Level{}, fmt.Errorf("universe metavariable %s not allowed", l.Name)
	default:
		return Level{}, fmt.Errorf("unsupported level kind %d", l.Kind)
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
		return expr.Level{}, fmt.Errorf("unsupported wire level kind %q", strings.TrimSpace(l.Kind))
	}
}
