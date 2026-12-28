package search

import (
	"maps"
	"slices"
	"strings"
	"unicode"

	"github.com/tmc/golean/exp/internal/leanindex"
	"github.com/tmc/golean/exp/synthesis"
)

// TypeShape summarizes the structural skeleton of a Lean type expression.
type TypeShape struct {
	ResultHead string   `json:"resultHead,omitempty"`
	HeadConst  string   `json:"headConst,omitempty"`
	ArgHeads   []string `json:"argHeads,omitempty"`
	TypeConsts []string `json:"typeConsts,omitempty"`
	Arity      int      `json:"arity"`
}

// Entry describes one indexed Lean declaration with its extracted structural
// type features and transitive axiom set.
type Entry struct {
	Name             string   `json:"name"`
	Module           string   `json:"module"`
	Kind             string   `json:"kind"`
	Type             string   `json:"type"`
	ResultHead       string   `json:"resultHead,omitempty"`
	HeadConst        string   `json:"headConst,omitempty"`
	ArgHeads         []string `json:"argHeads,omitempty"`
	TypeConsts       []string `json:"typeConsts,omitempty"`
	Arity            int      `json:"arity"`
	Axioms           []string `json:"axioms,omitempty"`
	IsTargetExcluded bool     `json:"isTargetExcluded,omitempty"`
}

// Index holds indexed Lean declarations and module dependency metadata for
// structural and name-based search. An Index is immutable after construction
// and safe for concurrent calls to [Index.Search], [Index.Lookup], and
// [Index.Entries].
type Index struct {
	modules    []string
	moduleDeps map[string][]string
	entries    []Entry
	byName     map[string]int
}

// Build constructs a search [Index] from a [leanindex.Index] and optional
// [synthesis.Record] corpus. Either input may be nil or empty; when both are
// provided, kernel AST shapes from corpus enrich the leanindex entries.
func Build(idx *leanindex.Index, corpus []synthesis.Record) *Index {
	corpusByName := make(map[string]synthesis.Record, len(corpus))
	for _, rec := range corpus {
		if rec.Name != "" {
			corpusByName[rec.Name] = rec
		}
	}

	seenModules := make(map[string]bool)
	moduleDeps := make(map[string][]string)
	entriesMap := make(map[string]Entry)

	if idx != nil {
		for _, m := range idx.Modules {
			if m != "" {
				seenModules[m] = true
			}
			if deps, err := idx.ModuleDependencies(m); err == nil && len(deps) > 0 {
				moduleDeps[m] = slices.Clone(deps)
			}
		}
		for name, rec := range idx.Declarations {
			if rec.Module != "" {
				seenModules[rec.Module] = true
			}
			shape := ParseTypeShape(rec.Type)
			consts := mergeSortedStrings(shape.TypeConsts, rec.TypeUses)
			entry := Entry{
				Name:       name,
				Module:     rec.Module,
				Kind:       rec.Kind,
				Type:       rec.Type,
				ResultHead: shape.ResultHead,
				HeadConst:  shape.HeadConst,
				ArgHeads:   slices.Clone(shape.ArgHeads),
				TypeConsts: consts,
				Arity:      shape.Arity,
				Axioms:     sortedUnique(rec.Axioms),
			}
			if srec, ok := corpusByName[name]; ok && len(srec.Statement) > 0 {
				astShape := ParseExprShape(srec.Statement)
				if astShape.ResultHead != "" {
					entry.ResultHead = astShape.ResultHead
				}
				if astShape.HeadConst != "" {
					entry.HeadConst = astShape.HeadConst
				}
				if astShape.Arity > 0 || len(astShape.ArgHeads) > 0 {
					entry.Arity = astShape.Arity
					entry.ArgHeads = slices.Clone(astShape.ArgHeads)
				}
				entry.TypeConsts = mergeSortedStrings(entry.TypeConsts, astShape.TypeConsts)
			}
			entriesMap[name] = entry
		}
	}

	// Include corpus-only records when idx is nil or lacks a record.
	for _, srec := range corpus {
		if srec.Name == "" {
			continue
		}
		if _, exists := entriesMap[srec.Name]; exists {
			continue
		}
		if srec.Module != "" {
			seenModules[srec.Module] = true
		}
		astShape := ParseExprShape(srec.Statement)
		entriesMap[srec.Name] = Entry{
			Name:       srec.Name,
			Module:     srec.Module,
			Kind:       srec.Kind,
			ResultHead: astShape.ResultHead,
			HeadConst:  astShape.HeadConst,
			ArgHeads:   slices.Clone(astShape.ArgHeads),
			TypeConsts: astShape.TypeConsts,
			Arity:      astShape.Arity,
		}
	}

	names := slices.Sorted(maps.Keys(entriesMap))
	entries := make([]Entry, 0, len(names))
	byName := make(map[string]int, len(names))
	for _, name := range names {
		byName[name] = len(entries)
		entries = append(entries, entriesMap[name])
	}
	modules := slices.Sorted(maps.Keys(seenModules))
	return &Index{
		modules:    modules,
		moduleDeps: moduleDeps,
		entries:    entries,
		byName:     byName,
	}
}

// ExcludeTargets returns a shallow copy of idx with the named declarations
// marked as target-excluded (IsTargetExcluded == true) to prevent answer
// leakage during search and benchmark evaluation.
func (idx *Index) ExcludeTargets(names ...string) *Index {
	if idx == nil {
		return &Index{}
	}
	excluded := make(map[string]bool, len(names))
	for _, n := range names {
		if n != "" {
			excluded[n] = true
		}
	}
	entries := make([]Entry, len(idx.entries))
	for i, e := range idx.entries {
		e.ArgHeads = slices.Clone(e.ArgHeads)
		e.TypeConsts = slices.Clone(e.TypeConsts)
		e.Axioms = slices.Clone(e.Axioms)
		if excluded[e.Name] {
			e.IsTargetExcluded = true
		}
		entries[i] = e
	}
	deps := make(map[string][]string, len(idx.moduleDeps))
	for k, v := range idx.moduleDeps {
		deps[k] = slices.Clone(v)
	}
	return &Index{
		modules:    slices.Clone(idx.modules),
		moduleDeps: deps,
		entries:    entries,
		byName:     maps.Clone(idx.byName),
	}
}

// Entries returns a defensive copy of all entries in sorted declaration-name order.
func (idx *Index) Entries() []Entry {
	if idx == nil {
		return nil
	}
	out := make([]Entry, len(idx.entries))
	for i, e := range idx.entries {
		e.ArgHeads = slices.Clone(e.ArgHeads)
		e.TypeConsts = slices.Clone(e.TypeConsts)
		e.Axioms = slices.Clone(e.Axioms)
		out[i] = e
	}
	return out
}

// Lookup returns the indexed entry for name, if present.
func (idx *Index) Lookup(name string) (Entry, bool) {
	if idx == nil {
		return Entry{}, false
	}
	pos, ok := idx.byName[name]
	if !ok {
		return Entry{}, false
	}
	e := idx.entries[pos]
	e.ArgHeads = slices.Clone(e.ArgHeads)
	e.TypeConsts = slices.Clone(e.TypeConsts)
	e.Axioms = slices.Clone(e.Axioms)
	return e, true
}

// Modules returns the sorted list of indexed modules.
func (idx *Index) Modules() []string {
	if idx == nil {
		return nil
	}
	return slices.Clone(idx.modules)
}

func (idx *Index) reachableModules(imported []string) map[string]bool {
	reach := make(map[string]bool, len(imported))
	queue := make([]string, 0, len(imported))
	for _, m := range imported {
		if m != "" && !reach[m] {
			reach[m] = true
			queue = append(queue, m)
		}
	}
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		for _, dep := range idx.moduleDeps[cur] {
			if !reach[dep] {
				reach[dep] = true
				queue = append(queue, dep)
			}
		}
	}
	return reach
}

// ParseExprShape extracts structural type features directly from a kernel
// [synthesis.Expr] postorder DAG.
func ParseExprShape(expr synthesis.Expr) TypeShape {
	if len(expr) == 0 {
		return TypeShape{}
	}
	constsSet := make(map[string]bool)
	for _, n := range expr {
		if n.Kind == "const" && len(n.Name) > 0 {
			constsSet[formatNameComponents(n.Name)] = true
		}
	}

	var argHeads []string
	arity := 0
	cur := len(expr) - 1
	visited := make([]bool, len(expr))
	for cur >= 0 && cur < len(expr) && !visited[cur] {
		visited[cur] = true
		n := expr[cur]
		if n.Kind == "forall" && len(n.Args) == 2 {
			arity++
			if h := exprHeadConst(expr, n.Args[0]); h != "" {
				argHeads = append(argHeads, h)
			}
			cur = n.Args[1]
			continue
		}
		if n.Kind == "let" && len(n.Args) == 3 {
			cur = n.Args[2]
			continue
		}
		break
	}

	resHead, spineArgs := unwindAppSpine(expr, cur)
	headConst := resHead
	switch resHead {
	case "Eq", "Ne":
		// Eq.{u} α lhs rhs -> lhs is spineArgs[1]
		if len(spineArgs) >= 2 {
			if lhsHead := exprHeadConst(expr, spineArgs[1]); lhsHead != "" {
				headConst = lhsHead
			}
		}
	case "Iff", "Not":
		if len(spineArgs) >= 1 {
			if inner := exprHeadConst(expr, spineArgs[0]); inner != "" {
				headConst = inner
			}
		}
	}

	return TypeShape{
		ResultHead: resHead,
		HeadConst:  headConst,
		ArgHeads:   argHeads,
		TypeConsts: slices.Sorted(maps.Keys(constsSet)),
		Arity:      arity,
	}
}

func formatNameComponents(parts []synthesis.Component) string {
	if len(parts) == 0 {
		return ""
	}
	if len(parts) == 1 {
		return parts[0].Text
	}
	var b strings.Builder
	for i, c := range parts {
		if i > 0 {
			b.WriteByte('.')
		}
		b.WriteString(c.Text)
	}
	return b.String()
}

func unwindAppSpine(expr synthesis.Expr, idx int) (string, []int) {
	var revArgs []int
	cur := idx
	for steps := 0; steps <= len(expr) && cur >= 0 && cur < len(expr); steps++ {
		n := expr[cur]
		if n.Kind == "app" && len(n.Args) == 2 {
			revArgs = append(revArgs, n.Args[1])
			cur = n.Args[0]
			continue
		}
		if n.Kind == "const" && len(n.Name) > 0 {
			slices.Reverse(revArgs)
			return formatNameComponents(n.Name), revArgs
		}
		return "", nil
	}
	return "", nil
}

func exprHeadConst(expr synthesis.Expr, idx int) string {
	head, _ := unwindAppSpine(expr, idx)
	return head
}

// ParseTypeShape parses a printed Lean 4 type signature into a [TypeShape],
// extracting binder arity, argument heads, result head, primary head constant,
// and referenced constants.
func ParseTypeShape(typeText string) TypeShape {
	s := normalizeSpaces(typeText)
	if s == "" {
		return TypeShape{}
	}

	boundVars := make(map[string]bool)
	consts := make(map[string]bool)
	var argHeads []string
	arity := 0

	rest := stripOuterParens(s)
	for {
		rest = stripOuterParens(strings.TrimSpace(rest))
		if rest == "" {
			break
		}

		// Leading universal quantifier: "∀ ..., body" or "forall ..., body"
		if afterQuant, ok := cutQuantifierPrefix(rest, "∀", "forall"); ok {
			commaIdx := indexTopLevelByte(afterQuant, ',')
			if commaIdx >= 0 {
				binderText := strings.TrimSpace(afterQuant[:commaIdx])
				bodyText := strings.TrimSpace(afterQuant[commaIdx+1:])
				n, heads := parseBinderSection(binderText, boundVars, consts)
				arity += n
				argHeads = append(argHeads, heads...)
				rest = bodyText
				continue
			}
		}

		// Top-level arrow: "A → B" or "A -> B" (including dependent "(a : T) → B")
		if arrowIdx, arrowLen := indexTopLevelArrow(rest); arrowIdx >= 0 {
			lhs := strings.TrimSpace(rest[:arrowIdx])
			rhs := strings.TrimSpace(rest[arrowIdx+arrowLen:])
			if isBinderGroup(lhs) {
				n, heads := parseBinderSection(lhs, boundVars, consts)
				arity += n
				argHeads = append(argHeads, heads...)
			} else {
				arity++
				collectTextConsts(lhs, boundVars, consts)
				if h := textResultHead(lhs, boundVars); h != "" {
					argHeads = append(argHeads, h)
				}
			}
			rest = rhs
			continue
		}
		break
	}

	collectTextConsts(rest, boundVars, consts)
	resHead, headConst := extractConclusionHeads(rest, boundVars)
	if resHead != "" {
		consts[resHead] = true
	}
	if headConst != "" {
		consts[headConst] = true
	}

	return TypeShape{
		ResultHead: resHead,
		HeadConst:  headConst,
		ArgHeads:   argHeads,
		TypeConsts: slices.Sorted(maps.Keys(consts)),
		Arity:      arity,
	}
}

func normalizeSpaces(s string) string {
	return strings.Join(strings.Fields(s), " ")
}

func stripOuterParens(s string) string {
	s = strings.TrimSpace(s)
	for len(s) >= 2 && s[0] == '(' && s[len(s)-1] == ')' {
		if matchingClose(s, 0) == len(s)-1 {
			s = strings.TrimSpace(s[1 : len(s)-1])
		} else {
			break
		}
	}
	return s
}

func matchingClose(s string, openIdx int) int {
	if openIdx >= len(s) {
		return -1
	}
	var openR, closeR rune
	switch {
	case s[openIdx] == '(':
		openR, closeR = '(', ')'
	case s[openIdx] == '{':
		openR, closeR = '{', '}'
	case s[openIdx] == '[':
		openR, closeR = '[', ']'
	case strings.HasPrefix(s[openIdx:], "⦃"):
		openR, closeR = '⦃', '⦄'
	default:
		return -1
	}
	depth := 0
	for i, r := range s[openIdx:] {
		if r == openR {
			depth++
		} else if r == closeR {
			depth--
			if depth == 0 {
				return openIdx + i
			}
		}
	}
	return -1
}

func cutQuantifierPrefix(s, sym, word string) (string, bool) {
	if strings.HasPrefix(s, sym) {
		return strings.TrimSpace(s[len(sym):]), true
	}
	if strings.HasPrefix(s, word) && len(s) > len(word) && isDelim(s[len(word)]) {
		return strings.TrimSpace(s[len(word):]), true
	}
	return "", false
}

func isDelim(b byte) bool {
	return b == ' ' || b == '\t' || b == '\n' || b == '(' || b == '{' || b == '['
}

func indexTopLevelByte(s string, target byte) int {
	depth := 0
	for i := 0; i < len(s); {
		switch {
		case strings.HasPrefix(s[i:], "⦃"):
			depth++
			i += len("⦃")
			continue
		case strings.HasPrefix(s[i:], "⦄"):
			if depth > 0 {
				depth--
			}
			i += len("⦄")
			continue
		}
		c := s[i]
		switch c {
		case '(', '{', '[':
			depth++
		case ')', '}', ']':
			if depth > 0 {
				depth--
			}
		default:
			if depth == 0 && c == target {
				return i
			}
		}
		i++
	}
	return -1
}

func indexTopLevelArrow(s string) (int, int) {
	depth := 0
	for i := 0; i < len(s); {
		switch {
		case strings.HasPrefix(s[i:], "⦃"):
			depth++
			i += len("⦃")
			continue
		case strings.HasPrefix(s[i:], "⦄"):
			if depth > 0 {
				depth--
			}
			i += len("⦄")
			continue
		}
		c := s[i]
		switch c {
		case '(', '{', '[':
			depth++
			i++
		case ')', '}', ']':
			if depth > 0 {
				depth--
			}
			i++
		default:
			if depth == 0 {
				if strings.HasPrefix(s[i:], "→") {
					return i, len("→")
				}
				if strings.HasPrefix(s[i:], "->") && (i == 0 || s[i-1] != '<') {
					return i, 2
				}
			}
			i++
		}
	}
	return -1, 0
}

func isBinderGroup(s string) bool {
	s = strings.TrimSpace(s)
	if len(s) < 2 {
		return false
	}
	switch {
	case s[0] == '(' && matchingClose(s, 0) == len(s)-1:
		return indexTopLevelByte(s[1:len(s)-1], ':') >= 0
	case s[0] == '{' && matchingClose(s, 0) == len(s)-1:
		return true
	case s[0] == '[' && matchingClose(s, 0) == len(s)-1:
		return true
	case strings.HasPrefix(s, "⦃") && strings.HasSuffix(s, "⦄"):
		return true
	default:
		return false
	}
}

func parseBinderSection(section string, boundVars, consts map[string]bool) (int, []string) {
	section = strings.TrimSpace(section)
	if section == "" {
		return 0, nil
	}
	var groups []string
	i := 0
	for i < len(section) {
		for i < len(section) && section[i] == ' ' {
			i++
		}
		if i >= len(section) {
			break
		}
		if section[i] == '(' || section[i] == '{' || section[i] == '[' || strings.HasPrefix(section[i:], "⦃") {
			end := matchingClose(section, i)
			if end > i {
				closeLen := 1
				if strings.HasPrefix(section[end:], "⦄") {
					closeLen = len("⦄")
				}
				groups = append(groups, section[i:end+closeLen])
				i = end + closeLen
				continue
			}
		}
		// Unbracketed binder tail, e.g. "a b : Nat" or "a b".
		groups = append(groups, strings.TrimSpace(section[i:]))
		break
	}

	arity := 0
	var argHeads []string
	for _, g := range groups {
		g = strings.TrimSpace(g)
		if g == "" {
			continue
		}
		isInst := false
		inner := g
		switch {
		case g[0] == '(' && g[len(g)-1] == ')':
			inner = strings.TrimSpace(g[1 : len(g)-1])
		case g[0] == '{' && g[len(g)-1] == '}':
			inner = strings.TrimSpace(g[1 : len(g)-1])
		case g[0] == '[' && g[len(g)-1] == ']':
			isInst = true
			inner = strings.TrimSpace(g[1 : len(g)-1])
		case strings.HasPrefix(g, "⦃") && strings.HasSuffix(g, "⦄"):
			inner = strings.TrimSpace(g[len("⦃") : len(g)-len("⦄")])
		}

		colon := indexTopLevelByte(inner, ':')
		if colon < 0 {
			if isInst {
				arity++
				collectTextConsts(inner, boundVars, consts)
				if h := textResultHead(inner, boundVars); h != "" {
					argHeads = append(argHeads, h)
				}
				continue
			}
			names := strings.Fields(inner)
			for _, name := range names {
				if isIdent(name) {
					boundVars[name] = true
					arity++
				}
			}
			continue
		}

		namesPart := strings.TrimSpace(inner[:colon])
		typePart := strings.TrimSpace(inner[colon+1:])
		collectTextConsts(typePart, boundVars, consts)
		head := textResultHead(typePart, boundVars)
		names := strings.Fields(namesPart)
		count := 0
		for _, name := range names {
			if isIdent(name) {
				boundVars[name] = true
				count++
			}
		}
		if count == 0 {
			count = 1
		}
		arity += count
		if head != "" {
			for k := 0; k < count; k++ {
				argHeads = append(argHeads, head)
			}
		}
	}
	return arity, argHeads
}

type opSpec struct {
	sym   string
	name  string
	isRel bool // relation whose LHS supplies HeadConst when concrete
}

// Ordered from lowest precedence to highest precedence.
var binaryOpLevels = [][]opSpec{
	{{sym: "↔", name: "Iff", isRel: true}, {sym: "<->", name: "Iff", isRel: true}},
	{{sym: "∨", name: "Or"}, {sym: `\/`, name: "Or"}},
	{{sym: "∧", name: "And"}, {sym: `/\`, name: "And"}},
	{
		{sym: "≠", name: "Ne", isRel: true},
		{sym: "!=", name: "Ne", isRel: true},
		{sym: "≤", name: "LE.le"},
		{sym: "<=", name: "LE.le"},
		{sym: "≥", name: "GE.ge"},
		{sym: ">=", name: "GE.ge"},
		{sym: "=", name: "Eq", isRel: true},
		{sym: "<", name: "LT.lt"},
		{sym: ">", name: "GT.gt"},
		{sym: "∈", name: "Membership.mem"},
		{sym: "⊆", name: "HasSubset.Subset"},
	},
	{{sym: "++", name: "HAppend.hAppend"}, {sym: "::", name: "List.cons"}},
	{{sym: "+", name: "HAdd.hAdd"}, {sym: "-", name: "HSub.hSub"}},
	{{sym: "*", name: "HMul.hMul"}, {sym: "/", name: "HDiv.hDiv"}, {sym: "%", name: "HMod.hMod"}},
}

func extractConclusionHeads(s string, boundVars map[string]bool) (resultHead, headConst string) {
	s = stripOuterParens(strings.TrimSpace(s))
	if s == "" {
		return "", ""
	}

	// Prefix quantifiers / negation.
	if _, ok := cutQuantifierPrefix(s, "∃", "exists"); ok {
		return "Exists", "Exists"
	}

	for _, level := range binaryOpLevels {
		if pos, spec, ok := indexTopLevelOp(s, level); ok {
			res := spec.name
			hc := res
			if spec.isRel {
				lhs := strings.TrimSpace(s[:pos])
				if lhsHead, _ := extractConclusionHeads(lhs, boundVars); lhsHead != "" {
					hc = lhsHead
				}
			}
			return res, hc
		}
	}

	if strings.HasPrefix(s, "¬") {
		inner := strings.TrimSpace(s[len("¬"):])
		hc := "Not"
		if innerHead, _ := extractConclusionHeads(inner, boundVars); innerHead != "" {
			hc = innerHead
		}
		return "Not", hc
	}

	// Prefix application: e.g. "Nat.add a b", "@Eq Nat (Nat.add a b) c", "BitVec 32".
	tokens := splitTopLevelApp(s)
	if len(tokens) == 0 {
		return "", ""
	}
	rawHead := tokens[0]
	explicit := strings.HasPrefix(rawHead, "@")
	head := strings.TrimPrefix(rawHead, "@")
	if !isConstCandidate(head, boundVars) {
		return "", ""
	}
	if head == "Eq" || head == "Ne" {
		lhsIdx := 1
		if explicit || len(tokens) >= 4 {
			lhsIdx = 2
		}
		if lhsIdx < len(tokens) {
			if lhsHead, _ := extractConclusionHeads(tokens[lhsIdx], boundVars); lhsHead != "" {
				return head, lhsHead
			}
		}
	}
	if (head == "Iff" || head == "Not") && len(tokens) >= 2 {
		if innerHead, _ := extractConclusionHeads(tokens[1], boundVars); innerHead != "" {
			return head, innerHead
		}
	}
	return head, head
}

func textResultHead(s string, boundVars map[string]bool) string {
	s = stripOuterParens(strings.TrimSpace(s))
	if s == "" {
		return ""
	}
	if idx, l := indexTopLevelArrow(s); idx >= 0 {
		return textResultHead(s[idx+l:], boundVars)
	}
	res, _ := extractConclusionHeads(s, boundVars)
	return res
}

func indexTopLevelOp(s string, ops []opSpec) (int, opSpec, bool) {
	depth := 0
	for i := 0; i < len(s); {
		switch {
		case strings.HasPrefix(s[i:], "⦃"):
			depth++
			i += len("⦃")
			continue
		case strings.HasPrefix(s[i:], "⦄"):
			if depth > 0 {
				depth--
			}
			i += len("⦄")
			continue
		}
		c := s[i]
		if c == '(' || c == '{' || c == '[' {
			depth++
			i++
			continue
		}
		if c == ')' || c == '}' || c == ']' {
			if depth > 0 {
				depth--
			}
			i++
			continue
		}
		if depth == 0 {
			for _, op := range ops {
				if matchOpAt(s, i, op.sym) {
					return i, op, true
				}
			}
		}
		i++
	}
	return -1, opSpec{}, false
}

func matchOpAt(s string, i int, sym string) bool {
	if !strings.HasPrefix(s[i:], sym) {
		return false
	}
	// Avoid matching part of a longer multi-character operator.
	switch sym {
	case "=":
		if i > 0 && (s[i-1] == '!' || s[i-1] == '<' || s[i-1] == '>' || s[i-1] == ':' || s[i-1] == '=') {
			return false
		}
		if i+1 < len(s) && (s[i+1] == '=' || s[i+1] == '>') {
			return false
		}
	case "<":
		if i+1 < len(s) && (s[i+1] == '=' || s[i+1] == '-' || s[i+1] == '<') {
			return false
		}
	case ">":
		if i > 0 && (s[i-1] == '-' || s[i-1] == '=' || s[i-1] == '>') {
			return false
		}
		if i+1 < len(s) && (s[i+1] == '=' || s[i+1] == '>') {
			return false
		}
	case "-":
		if i+1 < len(s) && s[i+1] == '>' {
			return false
		}
		if i > 0 && s[i-1] == '<' {
			return false
		}
	case "+":
		if i+1 < len(s) && s[i+1] == '+' {
			return false
		}
		if i > 0 && s[i-1] == '+' {
			return false
		}
	case "/":
		if i+1 < len(s) && s[i+1] == '\\' {
			return false
		}
		if i > 0 && s[i-1] == '\\' {
			return false
		}
	}
	return true
}

func splitTopLevelApp(s string) []string {
	var parts []string
	depth := 0
	start := -1
	for i := 0; i < len(s); {
		switch {
		case strings.HasPrefix(s[i:], "⦃"):
			if start < 0 {
				start = i
			}
			depth++
			i += len("⦃")
			continue
		case strings.HasPrefix(s[i:], "⦄"):
			if depth > 0 {
				depth--
			}
			i += len("⦄")
			continue
		}
		c := s[i]
		if depth == 0 && (c == ' ' || c == '\t' || c == '\n') {
			if start >= 0 {
				parts = append(parts, s[start:i])
				start = -1
			}
			i++
			continue
		}
		if start < 0 {
			start = i
		}
		switch c {
		case '(', '{', '[':
			depth++
		case ')', '}', ']':
			if depth > 0 {
				depth--
			}
		}
		i++
	}
	if start >= 0 {
		parts = append(parts, s[start:])
	}
	return parts
}

func collectTextConsts(s string, boundVars, consts map[string]bool) {
	// Record canonical constants for infix/prefix operators present anywhere in s.
	for _, level := range binaryOpLevels {
		for _, op := range level {
			for i := 0; i < len(s); i++ {
				if matchOpAt(s, i, op.sym) {
					consts[op.name] = true
					break
				}
			}
		}
	}
	if strings.Contains(s, "¬") {
		consts["Not"] = true
	}
	if strings.Contains(s, "∃") {
		consts["Exists"] = true
	}

	// Scan dotted identifier tokens.
	runes := []rune(s)
	for i := 0; i < len(runes); {
		if isIdentStart(runes[i]) {
			j := i + 1
			for j < len(runes) && (isIdentContinue(runes[j]) || runes[j] == '.') {
				j++
			}
			tok := strings.Trim(string(runes[i:j]), ".")
			if isConstCandidate(tok, boundVars) {
				consts[tok] = true
			}
			i = j
			continue
		}
		i++
	}
}

var leanKeywords = map[string]bool{
	"forall": true, "fun": true, "let": true, "in": true, "match": true,
	"with": true, "if": true, "then": true, "else": true, "do": true,
	"by": true, "where": true, "have": true, "show": true, "from": true,
	"exists": true, "Type": true, "Sort": true, "Prop": true,
}

func isIdentStart(r rune) bool {
	return unicode.IsLetter(r) || r == '_'
}

func isIdentContinue(r rune) bool {
	return unicode.IsLetter(r) || unicode.IsDigit(r) || r == '_' || r == '\''
}

func isIdent(s string) bool {
	if s == "" || leanKeywords[s] {
		return false
	}
	for i, r := range s {
		if i == 0 && !isIdentStart(r) {
			return false
		}
		if i > 0 && !isIdentContinue(r) {
			return false
		}
	}
	return true
}

func isConstCandidate(tok string, boundVars map[string]bool) bool {
	if tok == "" || leanKeywords[tok] || boundVars[tok] {
		return false
	}
	if tok == "_" {
		return false
	}
	// Dotted names (e.g. Nat.add, BitVec.ofNat) are always constant references.
	if strings.Contains(tok, ".") {
		return true
	}
	// Uppercase-leading identifiers (Nat, Eq, And, BitVec, List, True) are
	// standard types/constructors/propositions.
	first := rune(tok[0])
	if unicode.IsUpper(first) {
		return true
	}
	// Multi-character lowercase identifiers not bound by a quantifier (e.g.
	// user definitions such as `double`, `add_comm_wrap`, `step_lemma`) are
	// constants; single-letter lowercase names like a, b, x, n, h are likely
	// free/bound variables in goal snippets.
	return len(tok) > 1 && isIdent(tok)
}

func sortedUnique(in []string) []string {
	if len(in) == 0 {
		return nil
	}
	out := slices.Clone(in)
	slices.Sort(out)
	return slices.Compact(out)
}

func mergeSortedStrings(a, b []string) []string {
	if len(a) == 0 && len(b) == 0 {
		return nil
	}
	out := make([]string, 0, len(a)+len(b))
	out = append(out, a...)
	out = append(out, b...)
	slices.Sort(out)
	return slices.Compact(out)
}
