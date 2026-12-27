// Package synthesis exports kernel expressions and checks generated
// propositions against the declarations of a built Lean project.
package synthesis

import (
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"strconv"
	"strings"
	"unicode/utf8"
)

// Component is one part of a Lean name. Numeric components use decimal text.
type Component struct {
	Text    string `json:"text"`
	Numeric bool   `json:"numeric,omitempty"`
}

// Level is a universe expression. Param indices refer to the declaration's
// parameter list, starting at zero.
type Level struct {
	Kind  string  `json:"kind"`
	Index int     `json:"index,omitempty"`
	Args  []Level `json:"args,omitempty"`
}

// Expr is a postorder DAG. The final node is the root. A bvar index counts
// outwards from zero at the innermost binder. Only a binder's last child
// enters its scope. A node can therefore occur under several scopes.
type Expr []Node

// Node uses [domain,body] for lambda and forall, [type,value,body] for let,
// [function,argument] for app, and [object] for proj. Index identifies the
// projected field or bound variable. Hint is a display name only.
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

func decimal(s string) bool {
	return s != "" && (s == "0" || s[0] != '0') && strings.Trim(s, "0123456789") == ""
}

func validName(n []Component) bool {
	if len(n) == 0 {
		return false
	}
	for _, c := range n {
		if !utf8.ValidString(c.Text) || (c.Numeric && !decimal(c.Text)) {
			return false
		}
	}
	return true
}

func (l Level) valid(params, depth int) bool {
	if depth > 512 || (l.Kind != "param" && l.Index != 0) {
		return false
	}
	switch l.Kind {
	case "zero":
		return len(l.Args) == 0
	case "param":
		return l.Index >= 0 && l.Index < params && len(l.Args) == 0
	case "succ":
		return len(l.Args) == 1 && l.Args[0].valid(params, depth+1)
	case "max", "imax":
		return len(l.Args) == 2 && l.Args[0].valid(params, depth+1) && l.Args[1].valid(params, depth+1)
	}
	return false
}

func (n Node) valid(params int) bool {
	if n.Index < 0 || n.Index > 1<<31-1 || n.Index != 0 && n.Kind != "proj" && n.Kind != "bvar" {
		return false
	}
	if n.Kind == "const" || n.Kind == "proj" {
		if !validName(n.Name) {
			return false
		}
	} else if len(n.Name) != 0 {
		return false
	}
	if n.Kind != "const" && n.Kind != "sort" && len(n.Levels) != 0 {
		return false
	}
	for _, l := range n.Levels {
		if !l.valid(params, 0) {
			return false
		}
	}
	if n.Kind != "lambda" && n.Kind != "forall" && n.Binder != "" || n.Kind != "let" && n.NonDep {
		return false
	}
	if n.Literal != "" && n.Kind != "string" && n.Kind != "nat" {
		return false
	}
	if !utf8.ValidString(n.Literal) || !utf8.ValidString(n.Hint) {
		return false
	}
	switch n.Kind {
	case "lambda", "forall":
		switch n.Binder {
		case "default", "implicit", "strictImplicit", "instImplicit":
			return len(n.Args) == 2
		}
	case "let":
		return len(n.Args) == 3
	case "app":
		return len(n.Args) == 2
	case "proj":
		return len(n.Args) == 1
	case "const", "string", "bvar":
		return len(n.Args) == 0
	case "nat":
		return len(n.Args) == 0 && decimal(n.Literal)
	case "sort":
		return len(n.Args) == 0 && len(n.Levels) == 1
	}
	return false
}

// ID validates a closed expression and hashes its structure independently
// of binder hints, sharing and node numbering. Universe arity is significant.
func (e Expr) ID(parameters int) (string, error) {
	if len(e) == 0 || parameters < 0 || parameters > 65535 {
		return "", fmt.Errorf("empty expression or invalid universe arity")
	}
	hashes := make([][32]byte, len(e))
	used := make([]bool, len(e))
	// need is the minimum enclosing binder depth required by each subtree.
	// Unlike a visited bit, this also checks shared nodes in shallower scopes.
	need := make([]int, len(e))
	for i, n := range e {
		if !n.valid(parameters) {
			return "", fmt.Errorf("invalid %q node %d", n.Kind, i)
		}
		if n.Kind == "bvar" {
			need[i] = n.Index + 1
		}
		args := n.Args
		n.Args = nil
		n.Hint = ""
		data, err := json.Marshal(n)
		if err != nil {
			return "", err
		}
		h := sha256.New()
		h.Write(data)
		for k, j := range args {
			if j < 0 || j >= i {
				return "", fmt.Errorf("node %d has non-prior child %d", i, j)
			}
			used[j] = true
			depth := need[j]
			if k == len(args)-1 && (n.Kind == "lambda" || n.Kind == "forall" || n.Kind == "let") {
				depth--
			}
			need[i] = max(need[i], depth)
			h.Write(hashes[j][:])
		}
		h.Sum(hashes[i][:0])
	}
	last := len(e) - 1
	for i, ok := range used[:last] {
		if !ok {
			return "", fmt.Errorf("unreachable node %d", i)
		}
	}
	if need[last] != 0 {
		return "", fmt.Errorf("unbound variable at root (requires %d binders)", need[last])
	}
	return digest("expr", strconv.Itoa(parameters), hashes[last]), nil
}

func digest(kind string, fields ...any) string {
	b, err := json.Marshal(fields)
	if err != nil {
		return ""
	}
	return fmt.Sprintf("%x", sha256.Sum256(append([]byte("golean.synthesis/v1/"+kind+"\n"), b...)))
}
