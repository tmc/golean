package expr

import (
	"fmt"
	"slices"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"
)

// Component is one segment of a hierarchical Lean name.
// Numeric segments store decimal text with Numeric set to true.
type Component struct {
	Text    string
	Numeric bool
}

// Name is a hierarchical Lean identifier. A nil or empty slice represents
// the anonymous name.
type Name []Component

// StrName builds a Name from string components.
func StrName(parts ...string) Name {
	if len(parts) == 0 {
		return nil
	}
	n := make(Name, len(parts))
	for i, p := range parts {
		n[i] = Component{Text: p}
	}
	return n
}

// ParseName parses a Lean printed name such as "Nat.add", "Foo.0.bar",
// "[anonymous]", or guillemeted components like "Foo.«a [b]»".
func ParseName(s string) (Name, error) {
	if s == "" {
		return nil, fmt.Errorf("parse name: empty name")
	}
	if s == "[anonymous]" {
		return nil, nil
	}
	var out Name
	for len(s) > 0 {
		var comp Component
		if strings.HasPrefix(s, "«") {
			rest := s[len("«"):]
			end := strings.Index(rest, "»")
			if end < 0 {
				return nil, fmt.Errorf("parse name: unclosed guillemet in %q", s)
			}
			text := rest[:end]
			if !utf8.ValidString(text) {
				return nil, fmt.Errorf("parse name: invalid utf-8")
			}
			comp = Component{Text: text}
			s = rest[end+len("»"):]
			if len(s) > 0 {
				if s[0] != '.' {
					return nil, fmt.Errorf("parse name: unexpected character after guillemet in %q", s)
				}
				s = s[1:]
				if s == "" {
					return nil, fmt.Errorf("parse name: trailing dot")
				}
			}
		} else {
			dot := strings.IndexByte(s, '.')
			var part string
			if dot < 0 {
				part = s
				s = ""
			} else {
				part = s[:dot]
				s = s[dot+1:]
				if s == "" {
					return nil, fmt.Errorf("parse name: trailing dot")
				}
			}
			if part == "" {
				return nil, fmt.Errorf("parse name: empty component")
			}
			if !utf8.ValidString(part) {
				return nil, fmt.Errorf("parse name: invalid utf-8")
			}
			if strings.ContainsAny(part, "«»") {
				return nil, fmt.Errorf("parse name: unexpected guillemet in %q", part)
			}
			if isDecimal(part) {
				comp = Component{Text: part, Numeric: true}
			} else {
				comp = Component{Text: part}
			}
		}
		out = append(out, comp)
	}
	return out, nil
}

func isDecimal(s string) bool {
	if s == "" {
		return false
	}
	if s == "0" {
		return true
	}
	if s[0] < '1' || s[0] > '9' {
		return false
	}
	for i := 1; i < len(s); i++ {
		if s[i] < '0' || s[i] > '9' {
			return false
		}
	}
	return true
}

// Append returns a new Name with string component s appended.
func (n Name) Append(s string) Name {
	out := make(Name, len(n)+1)
	copy(out, n)
	out[len(n)] = Component{Text: s}
	return out
}

// Num returns a new Name with numeric component i appended.
func (n Name) Num(i uint64) Name {
	out := make(Name, len(n)+1)
	copy(out, n)
	out[len(n)] = Component{Text: strconv.FormatUint(i, 10), Numeric: true}
	return out
}

// IsAnonymous reports whether n is the anonymous name.
func (n Name) IsAnonymous() bool {
	return len(n) == 0
}

// Equal reports whether n and other have identical components.
func (n Name) Equal(other Name) bool {
	return slices.Equal(n, other)
}

// String formats n in Lean's dotted notation, wrapping non-identifier
// string components in guillemets («...»).
func (n Name) String() string {
	if len(n) == 0 {
		return "[anonymous]"
	}
	var b strings.Builder
	for i, c := range n {
		if i > 0 {
			b.WriteByte('.')
		}
		if c.Numeric {
			b.WriteString(c.Text)
			continue
		}
		if needsGuillemets(c.Text) {
			b.WriteString("«")
			b.WriteString(c.Text)
			b.WriteString("»")
		} else {
			b.WriteString(c.Text)
		}
	}
	return b.String()
}

func needsGuillemets(s string) bool {
	if s == "" || s == "[anonymous]" {
		return true
	}
	for i, r := range s {
		if i == 0 {
			if !isLeanIDFirst(r) {
				return true
			}
			continue
		}
		if !isLeanIDRest(r) {
			return true
		}
	}
	return false
}

func isLeanIDFirst(r rune) bool {
	if (r >= 'A' && r <= 'Z') || (r >= 'a' && r <= 'z') || r == '_' {
		return true
	}
	if r < 128 {
		return false
	}
	if r == '«' || r == '»' || unicode.IsSpace(r) {
		return false
	}
	return unicode.IsLetter(r)
}

func isLeanIDRest(r rune) bool {
	if isLeanIDFirst(r) || (r >= '0' && r <= '9') || r == '\'' || r == '!' || r == '?' {
		return true
	}
	if r >= '₀' && r <= '₉' {
		return true
	}
	return false
}

func validName(n Name) error {
	for i, c := range n {
		if !utf8.ValidString(c.Text) {
			return fmt.Errorf("component %d: invalid utf-8", i)
		}
		if c.Numeric && !isDecimal(c.Text) {
			return fmt.Errorf("component %d: invalid numeric component %q", i, c.Text)
		}
	}
	return nil
}
