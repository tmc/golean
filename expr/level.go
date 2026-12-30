package expr

import (
	"cmp"
	"slices"
	"strconv"
	"strings"
)

// LevelKind identifies the constructor of a universe [Level].
type LevelKind uint8

const (
	LevelZero LevelKind = iota
	LevelSucc
	LevelMax
	LevelIMax
	LevelParam
	LevelMVar
)

// Level represents a Lean 4 universe level expression.
// The zero value of Level is [Zero].
type Level struct {
	Kind LevelKind
	Name Name
	Args []Level
}

// Zero returns universe level 0.
func Zero() Level { return Level{Kind: LevelZero} }

// Succ returns l + 1.
func Succ(l Level) Level { return Level{Kind: LevelSucc, Args: []Level{l}} }

// Max returns max(a, b).
func Max(a, b Level) Level { return Level{Kind: LevelMax, Args: []Level{a, b}} }

// IMax returns imax(a, b).
func IMax(a, b Level) Level { return Level{Kind: LevelIMax, Args: []Level{a, b}} }

// Param returns a universe parameter named name.
func Param(name Name) Level { return Level{Kind: LevelParam, Name: name} }

// MVarLevel returns a universe metavariable named id.
func MVarLevel(id Name) Level { return Level{Kind: LevelMVar, Name: id} }

func (l Level) arg(i int) Level {
	if i >= 0 && i < len(l.Args) {
		return l.Args[i]
	}
	return Zero()
}

// Equal reports whether l and other are structurally identical.
// Call [Level.Normalize] on both operands to test semantic equivalence.
func (l Level) Equal(other Level) bool {
	return levelEqual(l, other, 0)
}

func levelEqual(a, b Level, depth int) bool {
	if depth > maxExprDepth || a.Kind != b.Kind {
		return false
	}
	switch a.Kind {
	case LevelZero:
		return true
	case LevelSucc:
		return levelEqual(a.arg(0), b.arg(0), depth+1)
	case LevelMax, LevelIMax:
		return levelEqual(a.arg(0), b.arg(0), depth+1) && levelEqual(a.arg(1), b.arg(1), depth+1)
	case LevelParam, LevelMVar:
		return a.Name.Equal(b.Name)
	default:
		return false
	}
}

// Subst replaces universe parameter occurrences matching params[i] with levels[i].
func (l Level) Subst(params []Name, levels []Level) Level {
	if len(params) == 0 || len(levels) == 0 {
		return l
	}
	return l.subst(params, levels, 0)
}

func (l Level) subst(params []Name, levels []Level, depth int) Level {
	if depth > maxExprDepth {
		return l
	}
	switch l.Kind {
	case LevelZero, LevelMVar:
		return l
	case LevelParam:
		n := min(len(params), len(levels))
		for i := 0; i < n; i++ {
			if l.Name.Equal(params[i]) {
				return levels[i]
			}
		}
		return l
	case LevelSucc:
		a := l.arg(0).subst(params, levels, depth+1)
		return Succ(a)
	case LevelMax:
		a := l.arg(0).subst(params, levels, depth+1)
		b := l.arg(1).subst(params, levels, depth+1)
		return Max(a, b)
	case LevelIMax:
		a := l.arg(0).subst(params, levels, depth+1)
		b := l.arg(1).subst(params, levels, depth+1)
		return IMax(a, b)
	default:
		return l
	}
}

// CollectParams returns the distinct universe parameter names referenced in l
// in deterministic traversal order.
func (l Level) CollectParams() []Name {
	var out []Name
	seen := make(map[string]struct{})
	var walk func(Level, int)
	walk = func(cur Level, depth int) {
		if depth > maxExprDepth {
			return
		}
		switch cur.Kind {
		case LevelParam:
			k := cur.Name.String()
			if _, ok := seen[k]; !ok {
				seen[k] = struct{}{}
				out = append(out, cur.Name)
			}
		case LevelSucc:
			walk(cur.arg(0), depth+1)
		case LevelMax, LevelIMax:
			walk(cur.arg(0), depth+1)
			walk(cur.arg(1), depth+1)
		}
	}
	walk(l, 0)
	return out
}

// Normalize returns a canonicalized normal form of l using Lean's universe
// simplification rules (imax(a, 0) = 0, imax(a, b+1) = max(a, b+1),
// max(0, a) = a, max(a, a) = a, subsumption, and sorted max terms).
func (l Level) Normalize() Level {
	return normalizeLevel(l, 0)
}

func normalizeLevel(l Level, depth int) Level {
	if depth > maxExprDepth {
		return l
	}
	switch l.Kind {
	case LevelZero, LevelParam, LevelMVar:
		return l
	case LevelSucc:
		return Succ(normalizeLevel(l.arg(0), depth+1))
	case LevelIMax:
		a := normalizeLevel(l.arg(0), depth+1)
		b := normalizeLevel(l.arg(1), depth+1)
		return mkIMaxNorm(a, b)
	case LevelMax:
		a := normalizeLevel(l.arg(0), depth+1)
		b := normalizeLevel(l.arg(1), depth+1)
		return mkMaxNorm(a, b)
	default:
		return l
	}
}

func mkIMaxNorm(a, b Level) Level {
	if b.Kind == LevelZero {
		return Zero()
	}
	if b.Kind == LevelSucc {
		return mkMaxNorm(a, b)
	}
	if a.Equal(b) {
		return a
	}
	return IMax(a, b)
}

type levelTerm struct {
	base   Level
	offset int
	key    string
}

func flattenMax(l Level, out *[]levelTerm) {
	if l.Kind == LevelMax {
		flattenMax(l.arg(0), out)
		flattenMax(l.arg(1), out)
		return
	}
	base, off := splitLevelOffset(l)
	*out = append(*out, levelTerm{base: base, offset: off, key: base.String()})
}

func addLevelOffset(base Level, offset int) Level {
	res := base
	for i := 0; i < offset; i++ {
		res = Succ(res)
	}
	return res
}

func splitLevelOffset(l Level) (Level, int) {
	off := 0
	for l.Kind == LevelSucc && off < maxExprDepth {
		l = l.arg(0)
		off++
	}
	return l, off
}

func mkMaxNorm(a, b Level) Level {
	if a.Kind == LevelZero {
		return b
	}
	if b.Kind == LevelZero {
		return a
	}
	if a.Equal(b) {
		return a
	}
	var terms []levelTerm
	flattenMax(a, &terms)
	flattenMax(b, &terms)

	// Deduplicate identical bases by keeping the maximum offset.
	byBase := make(map[string]levelTerm, len(terms))
	var keys []string
	maxNonZeroOff := -1
	hasNonZero := false
	for _, t := range terms {
		id := strconv.Itoa(int(t.base.Kind)) + ":" + t.key
		if cur, ok := byBase[id]; ok {
			if t.offset > cur.offset {
				byBase[id] = t
			}
		} else {
			byBase[id] = t
			keys = append(keys, id)
		}
		if t.base.Kind != LevelZero {
			hasNonZero = true
			if t.offset > maxNonZeroOff {
				maxNonZeroOff = t.offset
			}
		}
	}

	// Filter out numeral terms subsumed by a non-zero base with >= offset.
	var kept []levelTerm
	for _, id := range keys {
		t := byBase[id]
		if t.base.Kind == LevelZero && hasNonZero && t.offset <= maxNonZeroOff {
			continue
		}
		kept = append(kept, t)
	}
	if len(kept) == 0 {
		return Zero()
	}
	if len(kept) == 1 {
		return addLevelOffset(kept[0].base, kept[0].offset)
	}

	// Sort deterministically: numerals first (if any), then by base kind & string.
	slices.SortFunc(kept, func(x, y levelTerm) int {
		if x.base.Kind == LevelZero && y.base.Kind != LevelZero {
			return -1
		}
		if x.base.Kind != LevelZero && y.base.Kind == LevelZero {
			return 1
		}
		if c := cmp.Compare(x.base.Kind, y.base.Kind); c != 0 {
			return c
		}
		if c := cmp.Compare(x.key, y.key); c != 0 {
			return c
		}
		return cmp.Compare(x.offset, y.offset)
	})

	// Factor out any common positive offset across all terms so max(u+1, v+1) = (max u v) + 1.
	minOff := kept[0].offset
	for _, t := range kept[1:] {
		if t.offset < minOff {
			minOff = t.offset
		}
	}
	res := addLevelOffset(kept[len(kept)-1].base, kept[len(kept)-1].offset-minOff)
	for i := len(kept) - 2; i >= 0; i-- {
		left := addLevelOffset(kept[i].base, kept[i].offset-minOff)
		res = Max(left, res)
	}
	return addLevelOffset(res, minOff)
}

// String formats l in Lean universe notation.
func (l Level) String() string {
	return formatLevel(l, 0)
}

func formatLevel(l Level, depth int) string {
	if depth > maxExprDepth {
		return "<depth-limit>"
	}
	switch l.Kind {
	case LevelZero:
		return "0"
	case LevelParam:
		return l.Name.String()
	case LevelMVar:
		s := l.Name.String()
		if strings.HasPrefix(s, "?") {
			return s
		}
		return "?" + s
	case LevelSucc:
		base, off := splitLevelOffset(l)
		if base.Kind == LevelZero {
			return strconv.Itoa(off)
		}
		return formatLevel(base, depth+1) + " + " + strconv.Itoa(off)
	case LevelMax:
		return "max " + formatLevelArg(l.arg(0), depth+1) + " " + formatLevelArg(l.arg(1), depth+1)
	case LevelIMax:
		return "imax " + formatLevelArg(l.arg(0), depth+1) + " " + formatLevelArg(l.arg(1), depth+1)
	default:
		return "0"
	}
}

func formatLevelArg(l Level, depth int) string {
	s := formatLevel(l, depth)
	switch l.Kind {
	case LevelMax, LevelIMax:
		return "(" + s + ")"
	case LevelSucc:
		base, _ := splitLevelOffset(l)
		if base.Kind != LevelZero {
			return "(" + s + ")"
		}
	}
	return s
}

func hasMVarLevel(l Level, depth int) bool {
	if depth > maxExprDepth {
		return false
	}
	switch l.Kind {
	case LevelMVar:
		return true
	case LevelSucc:
		return hasMVarLevel(l.arg(0), depth+1)
	case LevelMax, LevelIMax:
		return hasMVarLevel(l.arg(0), depth+1) || hasMVarLevel(l.arg(1), depth+1)
	default:
		return false
	}
}
