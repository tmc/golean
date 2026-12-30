package expr

import (
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"fmt"
	"maps"
	"slices"
)

// Equal reports whether a and b are alpha-equivalent kernel expressions.
// Binder display names on [Lam], [Forall], and [Let] are ignored; binder
// kinds ([BinderInfo]) and [Let.NonDep] are significant. When stripMetadata is
// true, [MData] wrappers are unwrapped before comparing.
func Equal(a, b Expr, stripMetadata bool) bool {
	memo := make(map[[2]Expr]bool)
	visiting := make(map[[2]Expr]bool)
	return equalExpr(a, b, stripMetadata, 0, memo, visiting)
}

func unwrapMData(e Expr) (Expr, bool) {
	seen := make(map[Expr]bool)
	for depth := 0; depth <= maxExprDepth; depth++ {
		m, ok := e.(*MData)
		if !ok {
			return e, true
		}
		if seen[e] {
			return nil, false
		}
		seen[e] = true
		e = m.Inner
	}
	return nil, false
}

func equalExpr(a, b Expr, strip bool, depth int, memo, visiting map[[2]Expr]bool) bool {
	if depth > maxExprDepth {
		return false
	}
	if strip {
		var ok bool
		if a, ok = unwrapMData(a); !ok {
			return false
		}
		if b, ok = unwrapMData(b); !ok {
			return false
		}
	}
	if a == nil || b == nil {
		return a == b
	}
	if a == b {
		return true
	}
	pair := [2]Expr{a, b}
	if eq, ok := memo[pair]; ok {
		return eq
	}
	if visiting[pair] {
		return false
	}
	visiting[pair] = true
	defer delete(visiting, pair)

	var eq bool
	switch x := a.(type) {
	case *BVar:
		y, ok := b.(*BVar)
		eq = ok && x.Index == y.Index
	case *FVar:
		y, ok := b.(*FVar)
		eq = ok && x.ID.Equal(y.ID)
	case *MVar:
		y, ok := b.(*MVar)
		eq = ok && x.ID.Equal(y.ID)
	case *Sort:
		y, ok := b.(*Sort)
		eq = ok && x.Level.Equal(y.Level)
	case *Const:
		y, ok := b.(*Const)
		if ok && x.Name.Equal(y.Name) && len(x.Levels) == len(y.Levels) {
			eq = true
			for i := range x.Levels {
				if !x.Levels[i].Equal(y.Levels[i]) {
					eq = false
					break
				}
			}
		}
	case *App:
		y, ok := b.(*App)
		eq = ok &&
			equalExpr(x.Fn, y.Fn, strip, depth+1, memo, visiting) &&
			equalExpr(x.Arg, y.Arg, strip, depth+1, memo, visiting)
	case *Lam:
		y, ok := b.(*Lam)
		eq = ok && x.Binder == y.Binder &&
			equalExpr(x.Type, y.Type, strip, depth+1, memo, visiting) &&
			equalExpr(x.Body, y.Body, strip, depth+1, memo, visiting)
	case *Forall:
		y, ok := b.(*Forall)
		eq = ok && x.Binder == y.Binder &&
			equalExpr(x.Type, y.Type, strip, depth+1, memo, visiting) &&
			equalExpr(x.Body, y.Body, strip, depth+1, memo, visiting)
	case *Let:
		y, ok := b.(*Let)
		eq = ok && x.NonDep == y.NonDep &&
			equalExpr(x.Type, y.Type, strip, depth+1, memo, visiting) &&
			equalExpr(x.Value, y.Value, strip, depth+1, memo, visiting) &&
			equalExpr(x.Body, y.Body, strip, depth+1, memo, visiting)
	case *Lit:
		y, ok := b.(*Lit)
		if ok && x.Kind == y.Kind {
			if x.Kind == LitNat {
				eq = x.Nat == y.Nat
			} else {
				eq = x.Str == y.Str
			}
		}
	case *Proj:
		y, ok := b.(*Proj)
		eq = ok && x.Index == y.Index && x.TypeName.Equal(y.TypeName) &&
			equalExpr(x.Struct, y.Struct, strip, depth+1, memo, visiting)
	case *MData:
		y, ok := b.(*MData)
		eq = ok && maps.Equal(x.Data, y.Data) &&
			equalExpr(x.Inner, y.Inner, strip, depth+1, memo, visiting)
	}
	memo[pair] = eq
	return eq
}

// CanonicalHash computes a deterministic SHA-256 hex digest over the
// alpha-canonical kernel expression represented by e and universe parameters
// params. It strips [MData], drops binder display names, renames declared
// universe parameters positionally, and is invariant to DAG sharing.
func CanonicalHash(e Expr, params []Name) (string, error) {
	return hashExpr(e, params, true)
}

// ExactHash computes a deterministic SHA-256 hex digest over e and params,
// preserving [MData], binder display names, and original universe parameter
// names while remaining invariant to Go pointer sharing.
func ExactHash(e Expr, params []Name) (string, error) {
	return hashExpr(e, params, false)
}

func hashExpr(e Expr, params []Name, canonical bool) (string, error) {
	if e == nil {
		return "", fmt.Errorf("hash expr: nil expression")
	}
	univMap := make(map[string]int, len(params))
	for i, p := range params {
		k := p.String()
		if _, exists := univMap[k]; !exists {
			univMap[k] = i
		}
	}

	memo := make(map[Expr][32]byte)
	visiting := make(map[Expr]bool)

	var visit func(cur Expr, depth int) ([32]byte, error)
	visit = func(cur Expr, depth int) ([32]byte, error) {
		if cur == nil {
			return [32]byte{}, fmt.Errorf("hash expr: nil subexpression")
		}
		if depth > maxExprDepth {
			return [32]byte{}, fmt.Errorf("hash expr: expression depth limit exceeded")
		}
		if h, ok := memo[cur]; ok {
			return h, nil
		}
		if visiting[cur] {
			return [32]byte{}, fmt.Errorf("hash expr: cycle in expression DAG")
		}
		visiting[cur] = true
		defer delete(visiting, cur)

		if canonical {
			if m, ok := cur.(*MData); ok {
				h, err := visit(m.Inner, depth+1)
				if err != nil {
					return [32]byte{}, err
				}
				memo[cur] = h
				return h, nil
			}
		}

		h := sha256.New()
		switch n := cur.(type) {
		case *BVar:
			h.Write([]byte("bvar"))
			writeInt(h, n.Index)
		case *FVar:
			h.Write([]byte("fvar"))
			writeName(h, n.ID)
		case *MVar:
			h.Write([]byte("mvar"))
			writeName(h, n.ID)
		case *Sort:
			h.Write([]byte("sort"))
			if err := writeLevel(h, n.Level, canonical, univMap, 0); err != nil {
				return [32]byte{}, err
			}
		case *Const:
			h.Write([]byte("const"))
			writeName(h, n.Name)
			writeInt(h, len(n.Levels))
			for _, l := range n.Levels {
				if err := writeLevel(h, l, canonical, univMap, 0); err != nil {
					return [32]byte{}, err
				}
			}
		case *App:
			fnH, err := visit(n.Fn, depth+1)
			if err != nil {
				return [32]byte{}, err
			}
			argH, err := visit(n.Arg, depth+1)
			if err != nil {
				return [32]byte{}, err
			}
			h.Write([]byte("app"))
			h.Write(fnH[:])
			h.Write(argH[:])
		case *Lam:
			tyH, err := visit(n.Type, depth+1)
			if err != nil {
				return [32]byte{}, err
			}
			bodyH, err := visit(n.Body, depth+1)
			if err != nil {
				return [32]byte{}, err
			}
			h.Write([]byte("lam"))
			h.Write([]byte{byte(n.Binder)})
			if !canonical {
				writeName(h, n.Name)
			}
			h.Write(tyH[:])
			h.Write(bodyH[:])
		case *Forall:
			tyH, err := visit(n.Type, depth+1)
			if err != nil {
				return [32]byte{}, err
			}
			bodyH, err := visit(n.Body, depth+1)
			if err != nil {
				return [32]byte{}, err
			}
			h.Write([]byte("forall"))
			h.Write([]byte{byte(n.Binder)})
			if !canonical {
				writeName(h, n.Name)
			}
			h.Write(tyH[:])
			h.Write(bodyH[:])
		case *Let:
			tyH, err := visit(n.Type, depth+1)
			if err != nil {
				return [32]byte{}, err
			}
			valH, err := visit(n.Value, depth+1)
			if err != nil {
				return [32]byte{}, err
			}
			bodyH, err := visit(n.Body, depth+1)
			if err != nil {
				return [32]byte{}, err
			}
			h.Write([]byte("let"))
			if n.NonDep {
				h.Write([]byte{1})
			} else {
				h.Write([]byte{0})
			}
			if !canonical {
				writeName(h, n.Name)
			}
			h.Write(tyH[:])
			h.Write(valH[:])
			h.Write(bodyH[:])
		case *Lit:
			h.Write([]byte("lit"))
			h.Write([]byte{byte(n.Kind)})
			if n.Kind == LitNat {
				writeString(h, n.Nat)
			} else {
				writeString(h, n.Str)
			}
		case *Proj:
			sH, err := visit(n.Struct, depth+1)
			if err != nil {
				return [32]byte{}, err
			}
			h.Write([]byte("proj"))
			writeName(h, n.TypeName)
			writeInt(h, n.Index)
			h.Write(sH[:])
		case *MData:
			inH, err := visit(n.Inner, depth+1)
			if err != nil {
				return [32]byte{}, err
			}
			h.Write([]byte("mdata"))
			keys := slices.Sorted(maps.Keys(n.Data))
			writeInt(h, len(keys))
			for _, k := range keys {
				writeString(h, k)
				writeString(h, n.Data[k])
			}
			h.Write(inH[:])
		default:
			return [32]byte{}, fmt.Errorf("hash expr: unsupported node %T", cur)
		}

		var out [32]byte
		h.Sum(out[:0])
		memo[cur] = out
		return out, nil
	}

	rootH, err := visit(e, 0)
	if err != nil {
		return "", err
	}

	top := sha256.New()
	if canonical {
		top.Write([]byte("golean.expr/v1/canon\n"))
		writeInt(top, len(params))
	} else {
		top.Write([]byte("golean.expr/v1/exact\n"))
		writeInt(top, len(params))
		for _, p := range params {
			writeName(top, p)
		}
	}
	top.Write(rootH[:])
	return hex.EncodeToString(top.Sum(nil)), nil
}

func writeInt(h interface{ Write([]byte) (int, error) }, v int) {
	var buf [8]byte
	binary.LittleEndian.PutUint64(buf[:], uint64(v))
	_, _ = h.Write(buf[:])
}

func writeString(h interface{ Write([]byte) (int, error) }, s string) {
	writeInt(h, len(s))
	_, _ = h.Write([]byte(s))
}

func writeName(h interface{ Write([]byte) (int, error) }, n Name) {
	writeInt(h, len(n))
	for _, c := range n {
		if c.Numeric {
			_, _ = h.Write([]byte{1})
		} else {
			_, _ = h.Write([]byte{0})
		}
		writeString(h, c.Text)
	}
}

func writeLevel(h interface{ Write([]byte) (int, error) }, l Level, canonical bool, univMap map[string]int, depth int) error {
	if depth > maxExprDepth {
		return fmt.Errorf("hash expr: level depth limit exceeded")
	}
	_, _ = h.Write([]byte{byte(l.Kind)})
	switch l.Kind {
	case LevelZero:
		return nil
	case LevelSucc:
		return writeLevel(h, l.arg(0), canonical, univMap, depth+1)
	case LevelMax, LevelIMax:
		if err := writeLevel(h, l.arg(0), canonical, univMap, depth+1); err != nil {
			return err
		}
		return writeLevel(h, l.arg(1), canonical, univMap, depth+1)
	case LevelParam:
		if canonical {
			if idx, ok := univMap[l.Name.String()]; ok {
				_, _ = h.Write([]byte{1})
				writeInt(h, idx)
				return nil
			}
		}
		_, _ = h.Write([]byte{0})
		writeName(h, l.Name)
		return nil
	case LevelMVar:
		writeName(h, l.Name)
		return nil
	default:
		return fmt.Errorf("hash expr: unknown level kind %d", l.Kind)
	}
}
