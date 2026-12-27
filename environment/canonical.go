package environment

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"strconv"
	"strings"
)

// NormalizeType collapses whitespace runs in a pretty-printed Lean type for
// display comparison. Use [CanonicalTypeHash] for authoritative kernel-level
// statement identity checks.
func NormalizeType(pretty string) string {
	return strings.Join(strings.Fields(pretty), " ")
}

// ExactTypeHash computes a deterministic SHA-256 hex digest over universes and
// the exact postorder expression DAG in nodes, preserving binder names and
// metadata nodes.
func ExactTypeHash(universes []string, nodes []Node) (string, error) {
	return hashExpr(universes, nodes, false)
}

// CanonicalTypeHash computes a deterministic SHA-256 hex digest over the
// alpha-canonical kernel expression represented by universes and nodes.
//
// Canonicalization:
//   - strips metadata wrappers,
//   - drops bound variable pretty-print names on lambda, forall, and let while
//     preserving binder info (default/implicit/strict/inst), nonDep flags, and
//     de Bruijn indices,
//   - renames declared universe parameters positionally ($u0, $u1, ...),
//   - re-numbers the DAG in deterministic canonical postorder from the root.
func CanonicalTypeHash(universes []string, nodes []Node) (string, error) {
	return hashExpr(universes, nodes, true)
}

var levelQuotes = strings.NewReplacer("«", "", "»", "")

func hashExpr(universes []string, nodes []Node, canonical bool) (string, error) {
	if len(nodes) == 0 {
		return "", fmt.Errorf("empty expression nodes")
	}
	univMap := make(map[string]string, len(universes))
	for i, u := range universes {
		univMap[u] = "$u" + strconv.Itoa(i)
	}

	// Re-number in canonical postorder from the root while checking for cycles
	// and out-of-range indices.
	const (
		unvisited = 0
		visiting  = 1
		visited   = 2
	)
	state := make([]uint8, len(nodes))
	remap := make([]int, len(nodes))
	type canonNode struct {
		kind  string
		value string
		args  []int
	}
	var ordered []canonNode

	var visit func(idx int) (int, error)
	visit = func(idx int) (int, error) {
		if idx < 0 || idx >= len(nodes) {
			return 0, fmt.Errorf("expression node index %d out of range [0,%d)", idx, len(nodes))
		}
		if state[idx] == visited {
			return remap[idx], nil
		}
		if state[idx] == visiting {
			return 0, fmt.Errorf("cycle in expression DAG at node %d", idx)
		}
		state[idx] = visiting
		n := nodes[idx]

		if canonical && n.Kind == "metadata" {
			if len(n.Args) != 1 {
				return 0, fmt.Errorf("metadata node %d has %d args, want 1", idx, len(n.Args))
			}
			inner, err := visit(n.Args[0])
			if err != nil {
				return 0, err
			}
			state[idx] = visited
			remap[idx] = inner
			return inner, nil
		}

		args := make([]int, len(n.Args))
		for i, child := range n.Args {
			mapped, err := visit(child)
			if err != nil {
				return 0, err
			}
			args[i] = mapped
		}

		val := n.Value
		if canonical {
			if n.CanonicalLevels != "" && (n.Kind == "sort" || n.Kind == "const") {
				// Lean quotes generated $u0, $u1, ... identifiers. Preserve
				// the v1 spelling for closed levels with positional parameters.
				val = levelQuotes.Replace(n.CanonicalLevels)
				if n.Kind == "const" {
					if n.Constant == "" {
						return 0, fmt.Errorf("missing constant name at node %d", idx)
					}
					val = n.Constant + " " + val
				}
			} else {
				val = canonicalizeValue(n.Kind, n.Value, univMap)
			}
		}
		id := len(ordered)
		ordered = append(ordered, canonNode{kind: n.Kind, value: val, args: args})
		state[idx] = visited
		remap[idx] = id
		return id, nil
	}

	rootID, err := visit(len(nodes) - 1)
	if err != nil {
		return "", err
	}

	h := sha256.New()
	if canonical {
		fmt.Fprintf(h, "v1:canon:univs=%d\n", len(universes))
	} else {
		fmt.Fprintf(h, "v1:exact:univs=%d:", len(universes))
		for i, u := range universes {
			if i > 0 {
				h.Write([]byte{','})
			}
			fmt.Fprintf(h, "%d:%s", len(u), u)
		}
		h.Write([]byte{'\n'})
	}
	fmt.Fprintf(h, "root=%d:nodes=%d\n", rootID, len(ordered))
	for i, cn := range ordered {
		fmt.Fprintf(h, "%d:%s:%d:%s:[", i, cn.kind, len(cn.value), cn.value)
		for j, a := range cn.args {
			if j > 0 {
				h.Write([]byte{','})
			}
			fmt.Fprintf(h, "%d", a)
		}
		h.Write([]byte("]\n"))
	}
	return hex.EncodeToString(h.Sum(nil)), nil
}

func canonicalizeValue(kind, val string, univMap map[string]string) string {
	switch kind {
	case "lambda", "forall", "let":
		// query.lean encodes "{binderString bi} {name}" for lambda/forall and
		// "{nonDep} {name}" for let. Keep only the semantic prefix.
		prefix, _, _ := strings.Cut(val, " ")
		return prefix
	case "sort":
		if len(univMap) == 0 {
			return val
		}
		return replaceIdentTokens(val, univMap)
	case "const":
		// query.lean encodes "{constName} {levels}". Only rename universe
		// parameters inside the level list, never the constant name itself.
		if len(univMap) == 0 {
			return val
		}
		i := nameEnd(val)
		if !strings.HasPrefix(val[i:], " [") || !strings.HasSuffix(val, "]") {
			return val
		}
		return val[:i] + replaceIdentTokens(val[i:], univMap)
	default:
		return val
	}
}

// nameEnd finds the first separator in a printed Lean level. A quoted
// component of a name can contain spaces, brackets and even operators.
func nameEnd(s string) int {
	quoted := false
	for i, r := range s {
		switch r {
		case '«':
			quoted = true
		case '»':
			quoted = false
		case ' ', '\t', '\r', '\n', '[', ']', ',', '(', ')', '+':
			if !quoted {
				return i
			}
		}
	}
	return len(s)
}

func replaceIdentTokens(s string, repl map[string]string) string {
	var b strings.Builder
	b.Grow(len(s))
	for len(s) > 0 {
		end := nameEnd(s)
		if end == 0 {
			// All separators are ASCII.
			b.WriteByte(s[0])
			s = s[1:]
			continue
		}
		token := s[:end]
		if name, ok := repl[token]; ok {
			token = name
		}
		b.WriteString(token)
		s = s[end:]
	}
	return b.String()
}
