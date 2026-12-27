package source

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"regexp"
	"strings"
	"unicode"
)

var (
	moduleRe = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z][A-Za-z0-9_]*)*$`)
)

// ValidIdent reports whether s is a safe Lean identifier (possibly dotted).
// Unicode letters (such as α) are accepted; whitespace, punctuation, and
// control characters are rejected.
func ValidIdent(s string) bool {
	if s == "" {
		return false
	}
	for _, seg := range strings.Split(s, ".") {
		if seg == "" {
			return false
		}
		for i, r := range seg {
			if i == 0 {
				if !unicode.IsLetter(r) && r != '_' {
					return false
				}
			} else {
				if !unicode.IsLetter(r) && !unicode.IsDigit(r) && r != '_' && r != '\'' {
					return false
				}
			}
		}
	}
	return true
}

// ValidModuleName reports whether s is a valid Lean module name.
func ValidModuleName(s string) bool {
	return moduleRe.MatchString(s)
}

// Binder controls how a parameter binder is formatted in Lean 4.
type Binder int

const (
	BinderDefault Binder = iota
	BinderImplicit
	BinderStrictImplicit
	BinderInstance
)

// Param is a single typed parameter in a Lean declaration.
type Param struct {
	Name   string
	Type   string
	Binder Binder
}

func (p Param) render() (string, error) {
	t := strings.TrimSpace(p.Type)
	if t == "" {
		return "", fmt.Errorf("parameter %q has empty type", p.Name)
	}
	if p.Name != "" && !ValidIdent(p.Name) {
		return "", fmt.Errorf("invalid parameter name %q", p.Name)
	}
	body := t
	if p.Name != "" {
		body = p.Name + " : " + t
	}
	switch p.Binder {
	case BinderDefault:
		return "(" + body + ")", nil
	case BinderImplicit:
		return "{" + body + "}", nil
	case BinderStrictImplicit:
		return "⦃" + body + "⦄", nil
	case BinderInstance:
		return "[" + body + "]", nil
	default:
		return "", fmt.Errorf("unknown binder kind %d", p.Binder)
	}
}

// Decl is a top-level Lean declaration that can be rendered into a [File].
type Decl interface {
	render(b *strings.Builder) error
}

// Def defines a Lean `def` declaration.
type Def struct {
	Doc       string
	Name      string
	Universes []string
	Params    []Param
	Type      string
	Body      string
}

func (d Def) render(b *strings.Builder) error {
	return renderNamed(b, "def", d.Doc, d.Name, d.Universes, d.Params, d.Type, d.Body)
}

// Theorem defines a Lean `theorem` declaration.
type Theorem struct {
	Doc       string
	Name      string
	Universes []string
	Params    []Param
	Type      string
	Proof     string
}

func (t Theorem) render(b *strings.Builder) error {
	if strings.TrimSpace(t.Type) == "" {
		return fmt.Errorf("theorem %q requires an explicit type", t.Name)
	}
	return renderNamed(b, "theorem", t.Doc, t.Name, t.Universes, t.Params, t.Type, t.Proof)
}

// Example defines an anonymous Lean `example` declaration.
type Example struct {
	Params []Param
	Type   string
	Proof  string
}

func (e Example) render(b *strings.Builder) error {
	if strings.TrimSpace(e.Type) == "" {
		return fmt.Errorf("example requires an explicit type")
	}
	if strings.TrimSpace(e.Proof) == "" {
		return fmt.Errorf("example requires a proof body")
	}
	b.WriteString("example")
	if err := writeParams(b, e.Params); err != nil {
		return err
	}
	b.WriteString(" : ")
	b.WriteString(strings.TrimSpace(e.Type))
	writeBody(b, e.Proof)
	return nil
}

// Raw emits verbatim Lean source text as a declaration block.
type Raw string

func (r Raw) render(b *strings.Builder) error {
	s := strings.TrimSpace(string(r))
	if s == "" {
		return nil
	}
	b.WriteString(s)
	b.WriteByte('\n')
	return nil
}

// File represents a Lean 4 module source file.
type File struct {
	HeaderComment string
	Imports       []string
	Opens         []string
	Namespace     string
	Decls         []Decl
}

// Render formats f into deterministic Lean 4 source code.
func (f File) Render() (string, error) {
	var b strings.Builder
	if h := strings.TrimSpace(f.HeaderComment); h != "" {
		for _, line := range strings.Split(h, "\n") {
			if strings.TrimSpace(line) == "" {
				b.WriteString("--\n")
			} else {
				b.WriteString("-- ")
				b.WriteString(line)
				b.WriteByte('\n')
			}
		}
	}
	for _, imp := range f.Imports {
		if !ValidModuleName(imp) {
			return "", fmt.Errorf("invalid import %q", imp)
		}
		b.WriteString("import ")
		b.WriteString(imp)
		b.WriteByte('\n')
	}
	if len(f.Opens) > 0 {
		if b.Len() > 0 {
			b.WriteByte('\n')
		}
		for _, op := range f.Opens {
			if !ValidModuleName(op) {
				return "", fmt.Errorf("invalid open namespace %q", op)
			}
			b.WriteString("open ")
			b.WriteString(op)
			b.WriteByte('\n')
		}
	}
	if f.Namespace != "" {
		if !ValidModuleName(f.Namespace) {
			return "", fmt.Errorf("invalid namespace %q", f.Namespace)
		}
		if b.Len() > 0 {
			b.WriteByte('\n')
		}
		b.WriteString("namespace ")
		b.WriteString(f.Namespace)
		b.WriteByte('\n')
	}
	for _, d := range f.Decls {
		if d == nil {
			continue
		}
		if b.Len() > 0 {
			b.WriteByte('\n')
		}
		if err := d.render(&b); err != nil {
			return "", err
		}
	}
	if f.Namespace != "" {
		b.WriteString("\nend ")
		b.WriteString(f.Namespace)
		b.WriteByte('\n')
	}
	out := b.String()
	if out != "" && !strings.HasSuffix(out, "\n") {
		out += "\n"
	}
	return out, nil
}

// Digest returns the lowercase hex SHA-256 digest of src.
func Digest(src string) string {
	sum := sha256.Sum256([]byte(src))
	return hex.EncodeToString(sum[:])
}

func renderNamed(b *strings.Builder, kw, doc, name string, universes []string, params []Param, typ, body string) error {
	if !ValidIdent(name) {
		return fmt.Errorf("invalid %s name %q", kw, name)
	}
	if strings.TrimSpace(body) == "" {
		return fmt.Errorf("%s %q has empty body", kw, name)
	}
	if d := strings.TrimSpace(doc); d != "" {
		b.WriteString("/-- ")
		b.WriteString(d)
		b.WriteString(" -/\n")
	}
	b.WriteString(kw)
	b.WriteByte(' ')
	b.WriteString(name)
	if len(universes) > 0 {
		for _, u := range universes {
			if !ValidIdent(u) {
				return fmt.Errorf("invalid universe parameter %q", u)
			}
		}
		b.WriteString(".{")
		b.WriteString(strings.Join(universes, ", "))
		b.WriteByte('}')
	}
	if err := writeParams(b, params); err != nil {
		return err
	}
	if t := strings.TrimSpace(typ); t != "" {
		b.WriteString(" : ")
		b.WriteString(t)
	}
	writeBody(b, body)
	return nil
}

func writeParams(b *strings.Builder, params []Param) error {
	for _, p := range params {
		s, err := p.render()
		if err != nil {
			return err
		}
		b.WriteByte(' ')
		b.WriteString(s)
	}
	return nil
}

func writeBody(b *strings.Builder, body string) {
	trimmed := strings.TrimSpace(body)
	if strings.Contains(trimmed, "\n") {
		b.WriteString(" :=\n")
		for _, line := range strings.Split(trimmed, "\n") {
			if strings.TrimSpace(line) == "" {
				b.WriteByte('\n')
				continue
			}
			b.WriteString("  ")
			b.WriteString(line)
			b.WriteByte('\n')
		}
		return
	}
	b.WriteString(" := ")
	b.WriteString(trimmed)
	b.WriteByte('\n')
}
