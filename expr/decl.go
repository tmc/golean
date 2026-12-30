package expr

import (
	"fmt"
	"unicode/utf8"
)

// Safety classifies definition safety in the Lean kernel.
type Safety uint8

const (
	SafetySafe Safety = iota
	SafetyUnsafe
	SafetyPartial
)

// Decl is implemented by Lean kernel declaration AST types.
type Decl interface {
	isDecl()
	DeclName() Name
	LevelParams() []Name
	DeclType() Expr
	Validate() error
}

// AxiomDecl represents an axiom declaration.
type AxiomDecl struct {
	Name   Name
	Params []Name
	Type   Expr
	Unsafe bool
}

// DefDecl represents a definition declaration.
type DefDecl struct {
	Name   Name
	Params []Name
	Type   Expr
	Value  Expr
	Safety Safety
}

// TheoremDecl represents a theorem declaration.
type TheoremDecl struct {
	Name   Name
	Params []Name
	Type   Expr
	Value  Expr
}

// OpaqueDecl represents an opaque declaration.
type OpaqueDecl struct {
	Name   Name
	Params []Name
	Type   Expr
	Value  Expr
	Unsafe bool
}

func (*AxiomDecl) isDecl()   {}
func (*DefDecl) isDecl()     {}
func (*TheoremDecl) isDecl() {}
func (*OpaqueDecl) isDecl()  {}

func (d *AxiomDecl) DeclName() Name       { return d.Name }
func (d *AxiomDecl) LevelParams() []Name  { return d.Params }
func (d *AxiomDecl) DeclType() Expr       { return d.Type }
func (d *DefDecl) DeclName() Name         { return d.Name }
func (d *DefDecl) LevelParams() []Name    { return d.Params }
func (d *DefDecl) DeclType() Expr         { return d.Type }
func (d *TheoremDecl) DeclName() Name     { return d.Name }
func (d *TheoremDecl) LevelParams() []Name { return d.Params }
func (d *TheoremDecl) DeclType() Expr     { return d.Type }
func (d *OpaqueDecl) DeclName() Name      { return d.Name }
func (d *OpaqueDecl) LevelParams() []Name { return d.Params }
func (d *OpaqueDecl) DeclType() Expr      { return d.Type }

// Validate checks structural, closedness, and universe-parameter invariants of d.
func (d *AxiomDecl) Validate() error {
	if d == nil {
		return fmt.Errorf("validate axiom: nil declaration")
	}
	paramSet, err := validateHeader("axiom", d.Name, d.Params)
	if err != nil {
		return err
	}
	if err := validateExpr("axiom type", d.Type, paramSet); err != nil {
		return err
	}
	return nil
}

// Validate checks structural, closedness, and universe-parameter invariants of d.
func (d *DefDecl) Validate() error {
	if d == nil {
		return fmt.Errorf("validate def: nil declaration")
	}
	paramSet, err := validateHeader("def", d.Name, d.Params)
	if err != nil {
		return err
	}
	if d.Safety > SafetyPartial {
		return fmt.Errorf("validate def %s: invalid safety %d", d.Name, d.Safety)
	}
	if err := validateExpr("def type", d.Type, paramSet); err != nil {
		return err
	}
	if err := validateExpr("def value", d.Value, paramSet); err != nil {
		return err
	}
	return nil
}

// Validate checks structural, closedness, and universe-parameter invariants of d.
func (d *TheoremDecl) Validate() error {
	if d == nil {
		return fmt.Errorf("validate theorem: nil declaration")
	}
	paramSet, err := validateHeader("theorem", d.Name, d.Params)
	if err != nil {
		return err
	}
	if err := validateExpr("theorem type", d.Type, paramSet); err != nil {
		return err
	}
	if err := validateExpr("theorem value", d.Value, paramSet); err != nil {
		return err
	}
	return nil
}

// Validate checks structural, closedness, and universe-parameter invariants of d.
func (d *OpaqueDecl) Validate() error {
	if d == nil {
		return fmt.Errorf("validate opaque: nil declaration")
	}
	paramSet, err := validateHeader("opaque", d.Name, d.Params)
	if err != nil {
		return err
	}
	if err := validateExpr("opaque type", d.Type, paramSet); err != nil {
		return err
	}
	if err := validateExpr("opaque value", d.Value, paramSet); err != nil {
		return err
	}
	return nil
}

func validateHeader(kind string, name Name, params []Name) (map[string]struct{}, error) {
	if name.IsAnonymous() {
		return nil, fmt.Errorf("validate %s: anonymous declaration name", kind)
	}
	if err := validName(name); err != nil {
		return nil, fmt.Errorf("validate %s name: %w", kind, err)
	}
	paramSet := make(map[string]struct{}, len(params))
	for i, p := range params {
		if p.IsAnonymous() {
			return nil, fmt.Errorf("validate %s %s: anonymous universe parameter %d", kind, name, i)
		}
		if err := validName(p); err != nil {
			return nil, fmt.Errorf("validate %s %s universe parameter %d: %w", kind, name, i, err)
		}
		k := p.String()
		if _, dup := paramSet[k]; dup {
			return nil, fmt.Errorf("validate %s %s: duplicate universe parameter %s", kind, name, k)
		}
		paramSet[k] = struct{}{}
	}
	return paramSet, nil
}

func validateExpr(label string, root Expr, paramSet map[string]struct{}) error {
	if root == nil {
		return fmt.Errorf("validate %s: nil expression", label)
	}
	memo := make(map[Expr]int)
	visiting := make(map[Expr]bool)

	var check func(e Expr, depth int) (int, error)
	check = func(e Expr, depth int) (int, error) {
		if e == nil {
			return 0, fmt.Errorf("validate %s: nil subexpression", label)
		}
		if depth > maxExprDepth {
			return 0, fmt.Errorf("validate %s: expression depth limit exceeded", label)
		}
		if r, ok := memo[e]; ok {
			return r, nil
		}
		if visiting[e] {
			return 0, fmt.Errorf("validate %s: cycle in expression DAG", label)
		}
		visiting[e] = true
		defer delete(visiting, e)

		var need int
		switch n := e.(type) {
		case *BVar:
			if n.Index < 0 {
				return 0, fmt.Errorf("validate %s: negative bvar index %d", label, n.Index)
			}
			need = n.Index + 1
		case *FVar:
			return 0, fmt.Errorf("validate %s: unexpected free variable %s", label, n.ID)
		case *MVar:
			return 0, fmt.Errorf("validate %s: unexpected metavariable %s", label, n.ID)
		case *Sort:
			if err := validateLevel(label, n.Level, paramSet, 0); err != nil {
				return 0, err
			}
		case *Const:
			if n.Name.IsAnonymous() {
				return 0, fmt.Errorf("validate %s: anonymous constant name", label)
			}
			if err := validName(n.Name); err != nil {
				return 0, fmt.Errorf("validate %s constant: %w", label, err)
			}
			for _, l := range n.Levels {
				if err := validateLevel(label, l, paramSet, 0); err != nil {
					return 0, err
				}
			}
		case *App:
			r1, err := check(n.Fn, depth+1)
			if err != nil {
				return 0, err
			}
			r2, err := check(n.Arg, depth+1)
			if err != nil {
				return 0, err
			}
			need = max(r1, r2)
		case *Lam:
			if n.Binder > BinderInstImplicit {
				return 0, fmt.Errorf("validate %s: invalid binder info %d", label, n.Binder)
			}
			if err := validName(n.Name); err != nil {
				return 0, fmt.Errorf("validate %s binder name: %w", label, err)
			}
			rt, err := check(n.Type, depth+1)
			if err != nil {
				return 0, err
			}
			rb, err := check(n.Body, depth+1)
			if err != nil {
				return 0, err
			}
			if rb > 0 {
				rb--
			}
			need = max(rt, rb)
		case *Forall:
			if n.Binder > BinderInstImplicit {
				return 0, fmt.Errorf("validate %s: invalid binder info %d", label, n.Binder)
			}
			if err := validName(n.Name); err != nil {
				return 0, fmt.Errorf("validate %s binder name: %w", label, err)
			}
			rt, err := check(n.Type, depth+1)
			if err != nil {
				return 0, err
			}
			rb, err := check(n.Body, depth+1)
			if err != nil {
				return 0, err
			}
			if rb > 0 {
				rb--
			}
			need = max(rt, rb)
		case *Let:
			if err := validName(n.Name); err != nil {
				return 0, fmt.Errorf("validate %s let name: %w", label, err)
			}
			rt, err := check(n.Type, depth+1)
			if err != nil {
				return 0, err
			}
			rv, err := check(n.Value, depth+1)
			if err != nil {
				return 0, err
			}
			rb, err := check(n.Body, depth+1)
			if err != nil {
				return 0, err
			}
			if rb > 0 {
				rb--
			}
			need = max(rt, rv, rb)
		case *Lit:
			if n.Kind == LitNat {
				if !isDecimal(n.Nat) {
					return 0, fmt.Errorf("validate %s: invalid nat literal %q", label, n.Nat)
				}
			} else if n.Kind == LitString {
				if !utf8.ValidString(n.Str) {
					return 0, fmt.Errorf("validate %s: invalid utf-8 in string literal", label)
				}
			} else {
				return 0, fmt.Errorf("validate %s: invalid literal kind %d", label, n.Kind)
			}
		case *Proj:
			if n.TypeName.IsAnonymous() {
				return 0, fmt.Errorf("validate %s: anonymous proj type name", label)
			}
			if err := validName(n.TypeName); err != nil {
				return 0, fmt.Errorf("validate %s proj type name: %w", label, err)
			}
			if n.Index < 0 {
				return 0, fmt.Errorf("validate %s: negative proj index %d", label, n.Index)
			}
			rs, err := check(n.Struct, depth+1)
			if err != nil {
				return 0, err
			}
			need = rs
		case *MData:
			ri, err := check(n.Inner, depth+1)
			if err != nil {
				return 0, err
			}
			need = ri
		default:
			return 0, fmt.Errorf("validate %s: unsupported expr node %T", label, e)
		}
		memo[e] = need
		return need, nil
	}

	need, err := check(root, 0)
	if err != nil {
		return err
	}
	if need > 0 {
		return fmt.Errorf("validate %s: expression has loose bound variables (requires %d binders)", label, need)
	}
	return nil
}

func validateLevel(label string, l Level, paramSet map[string]struct{}, depth int) error {
	if depth > maxExprDepth {
		return fmt.Errorf("validate %s: level depth limit exceeded", label)
	}
	switch l.Kind {
	case LevelZero:
		return nil
	case LevelSucc:
		if len(l.Args) != 1 {
			return fmt.Errorf("validate %s: succ level expects 1 arg, got %d", label, len(l.Args))
		}
		return validateLevel(label, l.Args[0], paramSet, depth+1)
	case LevelMax, LevelIMax:
		if len(l.Args) != 2 {
			return fmt.Errorf("validate %s: level expects 2 args, got %d", label, len(l.Args))
		}
		if err := validateLevel(label, l.Args[0], paramSet, depth+1); err != nil {
			return err
		}
		return validateLevel(label, l.Args[1], paramSet, depth+1)
	case LevelParam:
		if l.Name.IsAnonymous() {
			return fmt.Errorf("validate %s: anonymous level parameter", label)
		}
		if _, ok := paramSet[l.Name.String()]; !ok {
			return fmt.Errorf("validate %s: undeclared level parameter %s", label, l.Name)
		}
		return nil
	case LevelMVar:
		return fmt.Errorf("validate %s: unexpected level metavariable %s", label, l.Name)
	default:
		return fmt.Errorf("validate %s: invalid level kind %d", label, l.Kind)
	}
}
