package environment

import (
	"fmt"
	"strconv"
	"strings"
	"unicode"

	"github.com/tmc/golean/expr"
)

// TypeAST decodes d.TypeExpr into a binder-aware [expr.Expr].
func (d *Declaration) TypeAST() (expr.Expr, error) {
	if d == nil {
		return nil, fmt.Errorf("type ast: nil declaration")
	}
	if len(d.TypeExpr) == 0 {
		return nil, fmt.Errorf("type ast for %q: empty type expression", d.Name)
	}
	e, err := DecodeExpr(d.TypeExpr)
	if err != nil {
		return nil, fmt.Errorf("type ast for %q: %w", d.Name, err)
	}
	return e, nil
}

// BodyAST decodes d.Body into a binder-aware [expr.Expr].
// It returns an error if the declaration body is unavailable.
func (d *Declaration) BodyAST() (expr.Expr, error) {
	if d == nil {
		return nil, fmt.Errorf("body ast: nil declaration")
	}
	if len(d.Body) == 0 {
		return nil, fmt.Errorf("body ast for %q: body unavailable", d.Name)
	}
	e, err := DecodeExpr(d.Body)
	if err != nil {
		return nil, fmt.Errorf("body ast for %q: %w", d.Name, err)
	}
	return e, nil
}

// DecodeExpr converts a postorder [Node] DAG emitted by Lean inspection into a
// shared [expr.Expr] DAG.
func DecodeExpr(nodes []Node) (expr.Expr, error) {
	if len(nodes) == 0 {
		return nil, fmt.Errorf("decode expr: empty node slice")
	}
	decoded := make([]expr.Expr, len(nodes))
	for i, n := range nodes {
		for _, child := range n.Args {
			if child < 0 || child >= i {
				return nil, fmt.Errorf("decode expr: node %d has non-prior child %d", i, child)
			}
		}
		var (
			cur expr.Expr
			err error
		)
		switch n.Kind {
		case "bvar":
			if len(n.Args) != 0 {
				return nil, fmt.Errorf("decode expr: bvar node %d has %d args, want 0", i, len(n.Args))
			}
			idx, aerr := strconv.Atoi(n.Value)
			if aerr != nil || idx < 0 {
				return nil, fmt.Errorf("decode expr: invalid bvar index %q at node %d", n.Value, i)
			}
			cur = expr.NewBVar(idx)

		case "fvar":
			if len(n.Args) != 0 {
				return nil, fmt.Errorf("decode expr: fvar node %d has %d args, want 0", i, len(n.Args))
			}
			id, perr := expr.ParseName(n.Value)
			if perr != nil {
				return nil, fmt.Errorf("decode expr: fvar node %d: %w", i, perr)
			}
			cur = expr.NewFVar(id)

		case "mvar":
			if len(n.Args) != 0 {
				return nil, fmt.Errorf("decode expr: mvar node %d has %d args, want 0", i, len(n.Args))
			}
			id, perr := expr.ParseName(n.Value)
			if perr != nil {
				return nil, fmt.Errorf("decode expr: mvar node %d: %w", i, perr)
			}
			cur = expr.NewMVar(id)

		case "sort":
			if len(n.Args) != 0 {
				return nil, fmt.Errorf("decode expr: sort node %d has %d args, want 0", i, len(n.Args))
			}
			lvl, lerr := parseLevel(n.Value)
			if lerr != nil {
				return nil, fmt.Errorf("decode expr: sort node %d: %w", i, lerr)
			}
			cur = expr.NewSort(lvl)

		case "const":
			if len(n.Args) != 0 {
				return nil, fmt.Errorf("decode expr: const node %d has %d args, want 0", i, len(n.Args))
			}
			name, levels, cerr := parseConstValue(n)
			if cerr != nil {
				return nil, fmt.Errorf("decode expr: const node %d: %w", i, cerr)
			}
			cur = expr.NewConst(name, levels...)

		case "app":
			if len(n.Args) != 2 {
				return nil, fmt.Errorf("decode expr: app node %d has %d args, want 2", i, len(n.Args))
			}
			cur = expr.NewApp(decoded[n.Args[0]], decoded[n.Args[1]])

		case "lambda":
			if len(n.Args) != 2 {
				return nil, fmt.Errorf("decode expr: lambda node %d has %d args, want 2", i, len(n.Args))
			}
			bi, name, berr := parseBinderAndName(n.Value)
			if berr != nil {
				return nil, fmt.Errorf("decode expr: lambda node %d: %w", i, berr)
			}
			cur = expr.NewLam(name, decoded[n.Args[0]], decoded[n.Args[1]], bi)

		case "forall":
			if len(n.Args) != 2 {
				return nil, fmt.Errorf("decode expr: forall node %d has %d args, want 2", i, len(n.Args))
			}
			bi, name, berr := parseBinderAndName(n.Value)
			if berr != nil {
				return nil, fmt.Errorf("decode expr: forall node %d: %w", i, berr)
			}
			cur = expr.NewForall(name, decoded[n.Args[0]], decoded[n.Args[1]], bi)

		case "let":
			if len(n.Args) != 3 {
				return nil, fmt.Errorf("decode expr: let node %d has %d args, want 3", i, len(n.Args))
			}
			nonDep, name, lerr := parseLetHeader(n.Value)
			if lerr != nil {
				return nil, fmt.Errorf("decode expr: let node %d: %w", i, lerr)
			}
			cur = expr.NewLet(name, decoded[n.Args[0]], decoded[n.Args[1]], decoded[n.Args[2]], nonDep)

		case "nat":
			if len(n.Args) != 0 {
				return nil, fmt.Errorf("decode expr: nat node %d has %d args, want 0", i, len(n.Args))
			}
			cur, err = expr.NatLit(n.Value)
			if err != nil {
				return nil, fmt.Errorf("decode expr: nat node %d: %w", i, err)
			}

		case "string":
			if len(n.Args) != 0 {
				return nil, fmt.Errorf("decode expr: string node %d has %d args, want 0", i, len(n.Args))
			}
			cur, err = expr.StrLit(n.Value)
			if err != nil {
				return nil, fmt.Errorf("decode expr: string node %d: %w", i, err)
			}

		case "metadata":
			if len(n.Args) != 1 {
				return nil, fmt.Errorf("decode expr: metadata node %d has %d args, want 1", i, len(n.Args))
			}
			cur = expr.NewMData(nil, decoded[n.Args[0]])

		case "proj":
			if len(n.Args) != 1 {
				return nil, fmt.Errorf("decode expr: proj node %d has %d args, want 1", i, len(n.Args))
			}
			last := strings.LastIndexByte(n.Value, ' ')
			if last <= 0 {
				return nil, fmt.Errorf("decode expr: invalid proj value %q at node %d", n.Value, i)
			}
			typeName, perr := expr.ParseName(n.Value[:last])
			if perr != nil {
				return nil, fmt.Errorf("decode expr: proj node %d: %w", i, perr)
			}
			idx, aerr := strconv.Atoi(n.Value[last+1:])
			if aerr != nil || idx < 0 {
				return nil, fmt.Errorf("decode expr: invalid proj index %q at node %d", n.Value[last+1:], i)
			}
			cur = expr.NewProj(typeName, idx, decoded[n.Args[0]])

		default:
			return nil, fmt.Errorf("decode expr: unknown node kind %q at node %d", n.Kind, i)
		}
		decoded[i] = cur
	}
	return decoded[len(decoded)-1], nil
}

func parseBinderAndName(val string) (expr.BinderInfo, expr.Name, error) {
	biStr, nameStr, ok := strings.Cut(val, " ")
	if !ok {
		return 0, nil, fmt.Errorf("invalid binder value %q", val)
	}
	bi, err := normalizeBinder(biStr)
	if err != nil {
		return 0, nil, err
	}
	name, err := expr.ParseName(nameStr)
	if err != nil {
		return 0, nil, err
	}
	return bi, name, nil
}

func normalizeBinder(s string) (expr.BinderInfo, error) {
	switch s {
	case "default":
		return expr.BinderDefault, nil
	case "implicit":
		return expr.BinderImplicit, nil
	case "strict", "strictImplicit":
		return expr.BinderStrictImplicit, nil
	case "inst", "instImplicit":
		return expr.BinderInstImplicit, nil
	default:
		return 0, fmt.Errorf("unknown binder kind %q", s)
	}
}

func parseLetHeader(val string) (bool, expr.Name, error) {
	ndStr, nameStr, ok := strings.Cut(val, " ")
	if !ok {
		return false, nil, fmt.Errorf("invalid let value %q", val)
	}
	var nonDep bool
	switch ndStr {
	case "true":
		nonDep = true
	case "false":
		nonDep = false
	default:
		return false, nil, fmt.Errorf("invalid let nonDep flag %q", ndStr)
	}
	name, err := expr.ParseName(nameStr)
	if err != nil {
		return false, nil, err
	}
	return nonDep, name, nil
}

func parseConstValue(n Node) (expr.Name, []expr.Level, error) {
	var nameStr, levelsStr string
	if n.Constant != "" {
		nameStr = n.Constant
		if rest, ok := strings.CutPrefix(n.Value, n.Constant); ok {
			levelsStr = strings.TrimSpace(rest)
		} else if n.Value != "" {
			end := nameEnd(n.Value)
			levelsStr = strings.TrimSpace(n.Value[end:])
		}
	} else {
		end := nameEnd(n.Value)
		nameStr = n.Value[:end]
		levelsStr = strings.TrimSpace(n.Value[end:])
	}
	name, err := expr.ParseName(nameStr)
	if err != nil {
		return nil, nil, err
	}
	if name.IsAnonymous() {
		return nil, nil, fmt.Errorf("anonymous constant name")
	}
	if levelsStr == "" {
		return name, nil, nil
	}
	levels, err := parseLevelList(levelsStr)
	if err != nil {
		return nil, nil, err
	}
	return name, levels, nil
}

type levelTokKind uint8

const (
	tokEOF levelTokKind = iota
	tokIdent
	tokLParen
	tokRParen
	tokLBrack
	tokRBrack
	tokComma
	tokPlus
)

type levelTok struct {
	kind   levelTokKind
	text   string
	quoted bool
}

func tokenizeLevels(s string) ([]levelTok, error) {
	var toks []levelTok
	i := 0
	for i < len(s) {
		r := rune(s[i])
		if r < 128 && (r == ' ' || r == '\t' || r == '\n' || r == '\r') {
			i++
			continue
		}
		if unicode.IsSpace(r) {
			var rw int
			for _, ru := range s[i:] {
				rw = len(string(ru))
				break
			}
			i += rw
			continue
		}
		switch s[i] {
		case '(':
			toks = append(toks, levelTok{kind: tokLParen, text: "("})
			i++
		case ')':
			toks = append(toks, levelTok{kind: tokRParen, text: ")"})
			i++
		case '[':
			toks = append(toks, levelTok{kind: tokLBrack, text: "["})
			i++
		case ']':
			toks = append(toks, levelTok{kind: tokRBrack, text: "]"})
			i++
		case ',':
			toks = append(toks, levelTok{kind: tokComma, text: ","})
			i++
		case '+':
			toks = append(toks, levelTok{kind: tokPlus, text: "+"})
			i++
		default:
			start := i
			inQuotes := false
			sawQuotes := false
			for i < len(s) {
				if strings.HasPrefix(s[i:], "«") {
					inQuotes = true
					sawQuotes = true
					i += len("«")
					continue
				}
				if strings.HasPrefix(s[i:], "»") {
					if !inQuotes {
						return nil, fmt.Errorf("unexpected closing guillemet in %q", s)
					}
					inQuotes = false
					i += len("»")
					continue
				}
				if !inQuotes {
					b := s[i]
					if b == ' ' || b == '\t' || b == '\n' || b == '\r' ||
						b == '(' || b == ')' || b == '[' || b == ']' || b == ',' || b == '+' {
						break
					}
				}
				i++
			}
			if inQuotes {
				return nil, fmt.Errorf("unclosed guillemet in %q", s)
			}
			toks = append(toks, levelTok{kind: tokIdent, text: s[start:i], quoted: sawQuotes})
		}
	}
	toks = append(toks, levelTok{kind: tokEOF})
	return toks, nil
}

type levelParser struct {
	toks []levelTok
	pos  int
}

func (p *levelParser) peek() levelTok {
	if p.pos < len(p.toks) {
		return p.toks[p.pos]
	}
	return levelTok{kind: tokEOF}
}

func (p *levelParser) next() levelTok {
	t := p.peek()
	if p.pos < len(p.toks) {
		p.pos++
	}
	return t
}

func parseLevel(s string) (expr.Level, error) {
	toks, err := tokenizeLevels(s)
	if err != nil {
		return expr.Level{}, err
	}
	p := &levelParser{toks: toks}
	lvl, err := p.parseLevelExpr()
	if err != nil {
		return expr.Level{}, err
	}
	if p.peek().kind != tokEOF {
		return expr.Level{}, fmt.Errorf("unexpected token %q in level %q", p.peek().text, s)
	}
	return lvl, nil
}

func parseLevelList(s string) ([]expr.Level, error) {
	toks, err := tokenizeLevels(s)
	if err != nil {
		return nil, err
	}
	p := &levelParser{toks: toks}
	if p.next().kind != tokLBrack {
		return nil, fmt.Errorf("expected '[' in level list %q", s)
	}
	var out []expr.Level
	if p.peek().kind != tokRBrack {
		for {
			lvl, err := p.parseLevelExpr()
			if err != nil {
				return nil, err
			}
			out = append(out, lvl)
			if p.peek().kind != tokComma {
				break
			}
			p.next()
		}
	}
	if p.next().kind != tokRBrack {
		return nil, fmt.Errorf("expected ']' in level list %q", s)
	}
	if p.peek().kind != tokEOF {
		return nil, fmt.Errorf("unexpected trailing token %q in level list %q", p.peek().text, s)
	}
	return out, nil
}

func (p *levelParser) parseLevelExpr() (expr.Level, error) {
	cur, err := p.parseApp()
	if err != nil {
		return expr.Level{}, err
	}
	for p.peek().kind == tokPlus {
		p.next()
		tok := p.next()
		if tok.kind != tokIdent || tok.quoted {
			return expr.Level{}, fmt.Errorf("expected integer offset after '+', got %q", tok.text)
		}
		k, err := strconv.Atoi(tok.text)
		if err != nil || k < 0 {
			return expr.Level{}, fmt.Errorf("invalid level offset %q", tok.text)
		}
		for i := 0; i < k; i++ {
			cur = expr.Succ(cur)
		}
	}
	return cur, nil
}

func (p *levelParser) parseApp() (expr.Level, error) {
	t := p.peek()
	if t.kind == tokIdent && !t.quoted {
		switch t.text {
		case "succ":
			p.next()
			arg, err := p.parseApp()
			if err != nil {
				return expr.Level{}, err
			}
			return expr.Succ(arg), nil
		case "max":
			p.next()
			a, err := p.parseAtom()
			if err != nil {
				return expr.Level{}, err
			}
			b, err := p.parseAtom()
			if err != nil {
				return expr.Level{}, err
			}
			return expr.Max(a, b), nil
		case "imax":
			p.next()
			a, err := p.parseAtom()
			if err != nil {
				return expr.Level{}, err
			}
			b, err := p.parseAtom()
			if err != nil {
				return expr.Level{}, err
			}
			return expr.IMax(a, b), nil
		}
	}
	return p.parseAtom()
}

func (p *levelParser) parseAtom() (expr.Level, error) {
	t := p.next()
	switch t.kind {
	case tokLParen:
		inner, err := p.parseLevelExpr()
		if err != nil {
			return expr.Level{}, err
		}
		if p.next().kind != tokRParen {
			return expr.Level{}, fmt.Errorf("missing ')' in level expression")
		}
		return inner, nil
	case tokIdent:
		if !t.quoted {
			if t.text == "zero" {
				return expr.Zero(), nil
			}
			if k, err := strconv.Atoi(t.text); err == nil && k >= 0 {
				cur := expr.Zero()
				for i := 0; i < k; i++ {
					cur = expr.Succ(cur)
				}
				return cur, nil
			}
			if rest, ok := strings.CutPrefix(t.text, "?"); ok {
				if rest == "" {
					return expr.Level{}, fmt.Errorf("empty level metavariable name")
				}
				id, err := expr.ParseName(rest)
				if err != nil {
					return expr.Level{}, err
				}
				return expr.MVarLevel(id), nil
			}
		}
		name, err := expr.ParseName(t.text)
		if err != nil {
			return expr.Level{}, err
		}
		return expr.Param(name), nil
	default:
		return expr.Level{}, fmt.Errorf("unexpected token %q in level expression", t.text)
	}
}
