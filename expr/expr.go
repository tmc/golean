package expr

import (
	"fmt"
	"maps"
	"slices"
	"strconv"
	"strings"
	"unicode/utf8"
)

const maxExprDepth = 1 << 16

// BinderInfo records how an argument bound by a lambda or forall binder is
// elaborated by Lean.
type BinderInfo uint8

const (
	BinderDefault BinderInfo = iota
	BinderImplicit
	BinderStrictImplicit
	BinderInstImplicit
)

// String returns the canonical Lean name for b.
func (b BinderInfo) String() string {
	switch b {
	case BinderDefault:
		return "default"
	case BinderImplicit:
		return "implicit"
	case BinderStrictImplicit:
		return "strictImplicit"
	case BinderInstImplicit:
		return "instImplicit"
	default:
		return fmt.Sprintf("BinderInfo(%d)", b)
	}
}

// LitKind identifies the constructor of a literal [Lit] expression.
type LitKind uint8

const (
	LitNat LitKind = iota
	LitString
)

// Expr is implemented by all Lean kernel expression AST nodes.
type Expr interface {
	isExpr()
	String() string
}

// BVar is a bound variable represented by its de Bruijn index (0 = innermost).
type BVar struct{ Index int }

// FVar is a free variable identified by ID.
type FVar struct{ ID Name }

// MVar is a metavariable identified by ID.
type MVar struct{ ID Name }

// Sort is a universe sort (`Sort l`).
type Sort struct{ Level Level }

// Const is a named constant instantiated at universe Levels.
type Const struct {
	Name   Name
	Levels []Level
}

// App is function application (`Fn Arg`).
type App struct{ Fn, Arg Expr }

// Lam is a lambda abstraction (`fun (Name : Type) => Body`).
type Lam struct {
	Name   Name
	Type   Expr
	Body   Expr
	Binder BinderInfo
}

// Forall is a dependent product / Pi type (`∀ (Name : Type), Body`).
type Forall struct {
	Name   Name
	Type   Expr
	Body   Expr
	Binder BinderInfo
}

// Let is a local let-binding (`let Name : Type := Value; Body`).
type Let struct {
	Name   Name
	Type   Expr
	Value  Expr
	Body   Expr
	NonDep bool
}

// Lit is a raw natural number or string literal.
type Lit struct {
	Kind LitKind
	Nat  string
	Str  string
}

// Proj is a structure field projection (`Struct.Index` for TypeName).
type Proj struct {
	TypeName Name
	Index    int
	Struct   Expr
}

// MData attaches opaque metadata to Inner without changing its kernel meaning.
type MData struct {
	Data  map[string]string
	Inner Expr
}

func (*BVar) isExpr()   {}
func (*FVar) isExpr()   {}
func (*MVar) isExpr()   {}
func (*Sort) isExpr()   {}
func (*Const) isExpr()  {}
func (*App) isExpr()    {}
func (*Lam) isExpr()    {}
func (*Forall) isExpr() {}
func (*Let) isExpr()    {}
func (*Lit) isExpr()    {}
func (*Proj) isExpr()   {}
func (*MData) isExpr()  {}

// NewBVar constructs a bound variable node with de Bruijn index.
func NewBVar(index int) *BVar { return &BVar{Index: index} }

// NewFVar constructs a free variable node.
func NewFVar(id Name) *FVar { return &FVar{ID: slices.Clone(id)} }

// NewMVar constructs a metavariable node.
func NewMVar(id Name) *MVar { return &MVar{ID: slices.Clone(id)} }

// NewSort constructs a universe sort node.
func NewSort(l Level) *Sort { return &Sort{Level: l} }

// NewConst constructs a constant reference instantiated at levels.
func NewConst(name Name, levels ...Level) *Const {
	return &Const{Name: slices.Clone(name), Levels: slices.Clone(levels)}
}

// NewApp constructs a function application.
func NewApp(fn, arg Expr) *App { return &App{Fn: fn, Arg: arg} }

// Apps folds left-associated applications fn arg0 arg1 ...
func Apps(fn Expr, args ...Expr) Expr {
	res := fn
	for _, a := range args {
		res = &App{Fn: res, Arg: a}
	}
	return res
}

// NewLam constructs a lambda abstraction.
func NewLam(name Name, ty, body Expr, bi BinderInfo) *Lam {
	return &Lam{Name: slices.Clone(name), Type: ty, Body: body, Binder: bi}
}

// NewForall constructs a forall / Pi binder.
func NewForall(name Name, ty, body Expr, bi BinderInfo) *Forall {
	return &Forall{Name: slices.Clone(name), Type: ty, Body: body, Binder: bi}
}

// Arrow constructs a non-dependent function type `dom -> cod`.
func Arrow(dom, cod Expr) *Forall {
	return &Forall{Type: dom, Body: cod, Binder: BinderDefault}
}

// NewLet constructs a let-binding expression.
func NewLet(name Name, ty, val, body Expr, nonDep bool) *Let {
	return &Let{Name: slices.Clone(name), Type: ty, Value: val, Body: body, NonDep: nonDep}
}

// NatLit constructs a natural number literal, validating decimal syntax.
func NatLit(n string) (*Lit, error) {
	if !isDecimal(n) {
		return nil, fmt.Errorf("invalid nat literal %q", n)
	}
	return &Lit{Kind: LitNat, Nat: n}, nil
}

// StrLit constructs a string literal, validating UTF-8 encoding.
func StrLit(s string) (*Lit, error) {
	if !utf8.ValidString(s) {
		return nil, fmt.Errorf("invalid utf-8 in string literal")
	}
	return &Lit{Kind: LitString, Str: s}, nil
}

// NewProj constructs a structure field projection.
func NewProj(typeName Name, index int, s Expr) *Proj {
	return &Proj{TypeName: slices.Clone(typeName), Index: index, Struct: s}
}

// NewMData constructs a metadata wrapper node, cloning data.
func NewMData(data map[string]string, inner Expr) *MData {
	return &MData{Data: maps.Clone(data), Inner: inner}
}

func (e *BVar) String() string   { return fmt.Sprintf("#%d", e.Index) }
func (e *FVar) String() string   { return fmt.Sprintf("fvar(%s)", e.ID) }
func (e *MVar) String() string   { return fmt.Sprintf("?%s", e.ID) }
func (e *Sort) String() string   { return formatSort(e.Level) }
func (e *Const) String() string  { return formatConst(e) }
func (e *App) String() string    { return formatExpr(e) }
func (e *Lam) String() string    { return formatExpr(e) }
func (e *Forall) String() string { return formatExpr(e) }
func (e *Let) String() string    { return formatExpr(e) }
func (e *Proj) String() string   { return formatExpr(e) }
func (e *MData) String() string  { return formatExpr(e) }

func (e *Lit) String() string {
	if e.Kind == LitString {
		return strconv.Quote(e.Str)
	}
	return e.Nat
}

func formatSort(l Level) string {
	if l.Kind == LevelZero {
		return "Prop"
	}
	if l.Kind == LevelSucc {
		if l.arg(0).Kind == LevelZero {
			return "Type"
		}
		return "Type (" + l.arg(0).String() + ")"
	}
	return "Sort (" + l.String() + ")"
}

func formatConst(c *Const) string {
	if len(c.Levels) == 0 {
		return c.Name.String()
	}
	parts := make([]string, len(c.Levels))
	for i, l := range c.Levels {
		parts[i] = l.String()
	}
	return c.Name.String() + ".{" + strings.Join(parts, ", ") + "}"
}

func formatExpr(root Expr) string {
	const maxLen = 4096
	visiting := make(map[Expr]bool)
	var b strings.Builder
	var write func(e Expr, depth int)
	write = func(e Expr, depth int) {
		if b.Len() >= maxLen {
			return
		}
		if e == nil {
			b.WriteString("<nil>")
			return
		}
		if depth > 256 {
			b.WriteString("...")
			return
		}
		if visiting[e] {
			b.WriteString("<cycle>")
			return
		}
		switch n := e.(type) {
		case *BVar, *FVar, *MVar, *Sort, *Const, *Lit:
			b.WriteString(e.String())
		case *App:
			visiting[e] = true
			write(n.Fn, depth+1)
			b.WriteByte(' ')
			switch n.Arg.(type) {
			case *App, *Lam, *Forall, *Let:
				b.WriteByte('(')
				write(n.Arg, depth+1)
				b.WriteByte(')')
			default:
				write(n.Arg, depth+1)
			}
			delete(visiting, e)
		case *Lam:
			visiting[e] = true
			b.WriteString("fun ")
			writeBinder(&b, n.Name, n.Binder, func() { write(n.Type, depth+1) })
			b.WriteString(" => ")
			write(n.Body, depth+1)
			delete(visiting, e)
		case *Forall:
			visiting[e] = true
			if n.Name.IsAnonymous() && n.Binder == BinderDefault && !HasLooseBVars(n.Body) {
				switch n.Type.(type) {
				case *Forall, *Lam, *Let:
					b.WriteByte('(')
					write(n.Type, depth+1)
					b.WriteByte(')')
				default:
					write(n.Type, depth+1)
				}
				b.WriteString(" -> ")
				write(n.Body, depth+1)
			} else {
				b.WriteString("forall ")
				writeBinder(&b, n.Name, n.Binder, func() { write(n.Type, depth+1) })
				b.WriteString(", ")
				write(n.Body, depth+1)
			}
			delete(visiting, e)
		case *Let:
			visiting[e] = true
			b.WriteString("let ")
			b.WriteString(n.Name.String())
			b.WriteString(" : ")
			write(n.Type, depth+1)
			b.WriteString(" := ")
			write(n.Value, depth+1)
			b.WriteString("; ")
			write(n.Body, depth+1)
			delete(visiting, e)
		case *Proj:
			visiting[e] = true
			write(n.Struct, depth+1)
			fmt.Fprintf(&b, ".%d", n.Index)
			delete(visiting, e)
		case *MData:
			visiting[e] = true
			write(n.Inner, depth+1)
			delete(visiting, e)
		}
	}
	write(root, 0)
	if b.Len() >= maxLen {
		return b.String()[:maxLen] + "..."
	}
	return b.String()
}

func writeBinder(b *strings.Builder, name Name, bi BinderInfo, writeType func()) {
	open, close := "(", ")"
	switch bi {
	case BinderImplicit:
		open, close = "{", "}"
	case BinderStrictImplicit:
		open, close = "{{", "}}"
	case BinderInstImplicit:
		open, close = "[", "]"
	}
	b.WriteString(open)
	if name.IsAnonymous() {
		b.WriteByte('_')
	} else {
		b.WriteString(name.String())
	}
	b.WriteString(" : ")
	writeType()
	b.WriteString(close)
}
