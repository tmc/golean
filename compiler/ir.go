package compiler

import (
	"encoding/json"
	"fmt"
	"strconv"
)

// A Description is what the Lean driver (driver.lean) prints about a
// Lake package.
type Description struct {
	ConstructorIndices []string      `json:"constructorIndices"`
	Root               string        `json:"root"`
	Modules            []string      `json:"modules"`
	Exports            []Export      `json:"exports"`
	Types              []TypeDef     `json:"types"`
	Decls              []Decl        `json:"decls"`
	Missing            []string      `json:"missing"`
	Theorems           []TheoremRef  `json:"theorems"`
	Policy             []PolicyEntry `json:"policy"`
	Axioms             []DeclAxioms  `json:"axioms"`
}

// A LeanType is a Lean type as the driver describes it.
type LeanType struct {
	Kind  string     `json:"kind"` // const, nat, term, proof, sort, fun, param, other
	Name  string     `json:"name"`
	Args  []LeanType `json:"args"`
	Value string     `json:"value"`
}

func (t LeanType) String() string {
	switch t.Kind {
	case "const":
		s := t.Name
		for _, a := range t.Args {
			as := a.String()
			if a.Kind == "const" && len(a.Args) > 0 {
				as = "(" + as + ")"
			}
			s += " " + as
		}
		return s
	case "nat":
		return t.Value
	}
	return "<" + t.Kind + ">"
}

type Export struct {
	Decl   string   `json:"decl"`
	Export string   `json:"export"`
	Module string   `json:"module"`
	Params []Param  `json:"params"`
	Ret    LeanType `json:"ret"`
	RetPp  string   `json:"retPp"`
	Doc    string   `json:"doc"`
}

type Param struct {
	Name string   `json:"name"`
	Type LeanType `json:"type"`
	Pp   string   `json:"pp"`
}

type TypeDef struct {
	Name      string    `json:"name"`
	IR        string    `json:"ir"`
	Structure bool      `json:"structure"`
	Params    int       `json:"params"`
	Indices   int       `json:"indices"`
	Recursive bool      `json:"recursive"`
	Trivial   *int      `json:"trivial"`
	Doc       string    `json:"doc"`
	Ctors     []CtorDef `json:"ctors"`
}

type CtorDef struct {
	Name   string     `json:"name"`
	Ctor   CtorInfo   `json:"ctor"`
	Arity  int        `json:"arity"`
	Fields []FieldDef `json:"fields"`
}

type FieldDef struct {
	Name   string   `json:"name"`
	Type   LeanType `json:"type"`
	Pp     string   `json:"pp"`
	Layout Layout   `json:"layout"`
}

// A Layout is where a constructor stores a field: ["erased"], ["void"],
// ["object", i], ["usize", i] or ["scalar", size, offset, irType].
type Layout struct {
	Kind   string
	Index  int
	Size   int
	Offset int
	Type   string
}

func (l *Layout) UnmarshalJSON(data []byte) error {
	var raw []json.RawMessage
	if err := json.Unmarshal(data, &raw); err != nil || len(raw) == 0 {
		return fmt.Errorf("bad layout %s", data)
	}
	if err := json.Unmarshal(raw[0], &l.Kind); err != nil {
		return err
	}
	var err error
	switch l.Kind {
	case "void", "erased":
		err = unmarshalAll(raw[1:])
	case "object", "usize":
		err = unmarshalAll(raw[1:], &l.Index)
	case "scalar":
		err = unmarshalAll(raw[1:], &l.Size, &l.Offset, &l.Type)
	default:
		return fmt.Errorf("unknown layout %q", l.Kind)
	}
	return err
}

type TheoremRef struct {
	Name   string   `json:"name"`
	Module string   `json:"module"`
	About  []string `json:"about"`
}

type PolicyEntry struct {
	Decl   string `json:"decl"`
	Reason string `json:"reason"`
}

type DeclAxioms struct {
	Decl   string   `json:"decl"`
	Axioms []string `json:"axioms"`
}

// A Decl is one compiled declaration: a function with a body, or an
// extern, whose implementation lean2go supplies.
type Decl struct {
	Name   string    `json:"name"`
	Sym    string    `json:"sym"`
	Params []IRParam `json:"params"`
	Type   string    `json:"type"`
	Body   []Stmt    `json:"body"`
	Extern bool      `json:"extern"`
}

type IRParam struct {
	X  int    `json:"x"`
	Ty string `json:"ty"`
}

type CtorInfo struct {
	Name  string `json:"name"`
	Cidx  int    `json:"cidx"`
	Size  int    `json:"size"`
	USize int    `json:"usize"`
	SSize int    `json:"ssize"`
}

// An Arg is a variable index, or -1 for an erased argument.
type Arg int

const Erased Arg = -1

func (a *Arg) UnmarshalJSON(data []byte) error {
	if string(data) == "null" {
		*a = Erased
		return nil
	}
	n, err := strconv.Atoi(string(data))
	*a = Arg(n)
	return err
}

// A Stmt is one statement of a function body. Op names which fields
// are set, after the driver's tag.
type Stmt struct {
	Op string
	// let, jp, set, setTag, uset, sset, case, ret, jmp.
	X, I, Off, Y int
	Ty           string
	Expr         Expr
	Params       []IRParam
	Body         []Stmt // jp
	Args         []Arg  // jmp
	Arg          Arg    // ret, set
	TypeName     string // case
	Alts         []Alt  // case
}

type Alt struct {
	Cidx *int   `json:"cidx"`
	Body []Stmt `json:"body"`
}

type Expr struct {
	Op     string
	Ctor   CtorInfo
	N, I   int
	X      int
	Fn     string
	Args   []Arg
	Ty     string
	Lit    string
	Update bool
}

func unmarshalAll(raw []json.RawMessage, vs ...any) error {
	if len(raw) != len(vs) {
		return fmt.Errorf("got %d fields, want %d", len(raw), len(vs))
	}
	for i, v := range vs {
		if err := json.Unmarshal(raw[i], v); err != nil {
			return err
		}
	}
	return nil
}

func (s *Stmt) UnmarshalJSON(data []byte) error {
	var raw []json.RawMessage
	if err := json.Unmarshal(data, &raw); err != nil || len(raw) == 0 {
		return fmt.Errorf("bad statement %s", data)
	}
	if err := json.Unmarshal(raw[0], &s.Op); err != nil {
		return err
	}
	r := raw[1:]
	var err error
	switch s.Op {
	case "let":
		err = unmarshalAll(r, &s.X, &s.Ty, &s.Expr)
	case "jp":
		err = unmarshalAll(r, &s.X, &s.Params, &s.Body)
	case "set":
		err = unmarshalAll(r, &s.X, &s.I, &s.Arg)
	case "setTag":
		err = unmarshalAll(r, &s.X, &s.I)
	case "uset":
		err = unmarshalAll(r, &s.X, &s.I, &s.Y)
	case "sset":
		err = unmarshalAll(r, &s.X, &s.I, &s.Off, &s.Y, &s.Ty)
	case "case":
		err = unmarshalAll(r, &s.TypeName, &s.X, &s.Ty, &s.Alts)
	case "ret":
		err = unmarshalAll(r, &s.Arg)
	case "jmp":
		err = unmarshalAll(r, &s.X, &s.Args)
	case "unreachable":
		err = unmarshalAll(r)
	default:
		err = fmt.Errorf("unknown statement %q", s.Op)
	}
	if err != nil {
		return fmt.Errorf("statement %s: %w", s.Op, err)
	}
	return nil
}

func (e *Expr) UnmarshalJSON(data []byte) error {
	var raw []json.RawMessage
	if err := json.Unmarshal(data, &raw); err != nil || len(raw) == 0 {
		return fmt.Errorf("bad expression %s", data)
	}
	if err := json.Unmarshal(raw[0], &e.Op); err != nil {
		return err
	}
	r := raw[1:]
	var err error
	switch e.Op {
	case "ctor":
		err = unmarshalAll(r, &e.Ctor, &e.Args)
	case "reset":
		err = unmarshalAll(r, &e.N, &e.X)
	case "reuse":
		err = unmarshalAll(r, &e.X, &e.Ctor, &e.Update, &e.Args)
	case "proj", "uproj":
		err = unmarshalAll(r, &e.I, &e.X)
	case "sproj":
		err = unmarshalAll(r, &e.N, &e.I, &e.X)
	case "fap", "pap":
		err = unmarshalAll(r, &e.Fn, &e.Args)
	case "ap":
		err = unmarshalAll(r, &e.X, &e.Args)
	case "box":
		err = unmarshalAll(r, &e.Ty, &e.X)
	case "unbox", "isShared":
		err = unmarshalAll(r, &e.X)
	case "num", "str":
		err = unmarshalAll(r, &e.Lit)
	default:
		err = fmt.Errorf("unknown expression %q", e.Op)
	}
	if err != nil {
		return fmt.Errorf("expression %s: %w", e.Op, err)
	}
	return nil
}
