package bind

import (
	_ "embed"
	"fmt"

	"github.com/tmc/golean/compiler"
)

// The generated package can live outside the GoLean module. Keep these
// private helpers in that package so they need no public runtime API.
//
//go:embed array.go.txt
var arraySource string

//go:embed except.go.txt
var exceptSource string

//go:embed payload.go.txt
var payloadSource string

func simple(t compiler.LeanType, name string) bool {
	return t.Kind == "const" && t.Name == name && len(t.Args) == 0
}

func (r *resolver) array(t compiler.LeanType, ir string) (boundType, error) {
	if ir == "object" && len(t.Args) == 1 {
		switch {
		case simple(t.Args[0], "UInt64"):
			r.arrays = true
			return boundType{kind: kindArrayUInt64, public: "[]uint64", raw: "lean.Object", zero: "nil"}, nil
		case simple(t.Args[0], "String"):
			r.arrays = true
			return boundType{kind: kindArrayString, public: "[]string", raw: "lean.Object", zero: "nil"}, nil
		}
	}
	return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q: expected Array UInt64 or Array String with object IR", t, ir)
}

// Only results may use Except. The success payload is boxed, including
// UInt64, even though a bare UInt64 result would have unboxed u64 IR.
func (r *resolver) result(t compiler.LeanType, ir string) (boundType, error) {
	if t.Kind != "const" || t.Name != "Except" {
		return r.resolve(t, ir)
	}
	if ir != "object" || len(t.Args) != 2 || !simple(t.Args[0], "String") {
		return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q: expected Except String α with object IR", t, ir)
	}
	payload := t.Args[1]
	var b boundType
	switch {
	case simple(payload, "UInt64"):
		b = boundType{kind: kindScalar, public: "uint64", raw: "lean.Object", zero: "0"}
	case simple(payload, "String"), simple(payload, "ByteArray"), payload.Kind == "const" && payload.Name == "Array":
		var err error
		b, err = r.resolve(payload, "object")
		if err != nil {
			return boundType{}, err
		}
	default:
		return boundType{}, fmt.Errorf("unsupported Except success type %s", payload)
	}
	b.except = true
	r.exceptions = true
	return b, nil
}

func (r *resolver) helpers() string {
	var src string
	if r.arrays || r.exceptions {
		src = payloadSource
	}
	if r.arrays {
		src += arraySource
	}
	if r.exceptions {
		src += exceptSource
	}
	return src
}
