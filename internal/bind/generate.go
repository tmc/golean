// Package bind generates checked Go signatures for a small Lean export ABI.
package bind

import (
	"bytes"
	"cmp"
	"fmt"
	"go/format"
	"go/token"
	"regexp"
	"slices"
	"strings"

	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/liblean"
)

type scalarSpec struct {
	public, raw, ir, zero string
	size                  int
	getter, setter        string
}

var scalarSpecs = map[string]scalarSpec{
	"UInt8":  {"uint8", "uint8", "u8", "0", 1, "CtorGetUint8", "CtorSetUint8"},
	"UInt16": {"uint16", "uint16", "u16", "0", 2, "CtorGetUint16", "CtorSetUint16"},
	"UInt32": {"uint32", "uint32", "u32", "0", 4, "CtorGetUint32", "CtorSetUint32"},
	"UInt64": {"uint64", "uint64", "u64", "0", 8, "CtorGetUint64", "CtorSetUint64"},
	"Bool":   {"bool", "uint8", "u8", "false", 1, "CtorGetUint8", "CtorSetUint8"},
}

var module = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9]*(\.[A-Za-z][A-Za-z0-9]*)*$`)
var ident = regexp.MustCompile(`^[a-zA-Z][a-zA-Z0-9_]*$`)

type typeKind int

const (
	kindScalar typeKind = iota
	kindBool
	kindString
	kindByteArray
	kindOptionUInt64
	kindStruct
	kindArrayUInt64
	kindArrayString
)

type boundType struct {
	kind   typeKind
	public string
	raw    string
	zero   string
	st     *boundStruct
	except bool
}

type boundField struct {
	leanName string
	goName   string
	spec     scalarSpec
	offset   uint32
}

type boundStruct struct {
	leanName string
	goName   string
	ssize    uint32
	fields   []boundField
}

type resolver struct {
	arrays, exceptions bool
	typeDefs           map[string]compiler.TypeDef
	dupTypes           map[string]bool
	structsByLean      map[string]*boundStruct
	structsByGo        map[string]*boundStruct
}

func newResolver(types []compiler.TypeDef) *resolver {
	r := &resolver{
		typeDefs:      make(map[string]compiler.TypeDef, len(types)),
		dupTypes:      make(map[string]bool),
		structsByLean: make(map[string]*boundStruct),
		structsByGo:   make(map[string]*boundStruct),
	}
	for _, td := range types {
		if _, exists := r.typeDefs[td.Name]; exists {
			r.dupTypes[td.Name] = true
			continue
		}
		r.typeDefs[td.Name] = td
	}
	return r
}

func (r *resolver) resolve(ty compiler.LeanType, ir string) (boundType, error) {
	if ty.Kind != "const" {
		return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
	}
	if ty.Name == "Array" {
		return r.array(ty, ir)
	}
	if ty.Name == "Except" {
		return boundType{}, fmt.Errorf("Except is supported only as a result")
	}
	if ty.Name == "Option" {
		if len(ty.Args) != 1 || ty.Args[0].Kind != "const" || ty.Args[0].Name != "UInt64" || len(ty.Args[0].Args) != 0 {
			return boundType{}, fmt.Errorf("unsupported Lean type %s: only Option UInt64 is supported", ty)
		}
		if ir != "tobject" {
			return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
		}
		return boundType{kind: kindOptionUInt64, public: "*uint64", raw: "lean.Object", zero: "nil"}, nil
	}
	if len(ty.Args) != 0 {
		return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
	}
	if s, ok := scalarSpecs[ty.Name]; ok {
		if s.ir != ir {
			return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
		}
		k := kindScalar
		if ty.Name == "Bool" {
			k = kindBool
		}
		return boundType{kind: k, public: s.public, raw: s.raw, zero: s.zero}, nil
	}
	switch ty.Name {
	case "String":
		if ir != "object" {
			return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
		}
		return boundType{kind: kindString, public: "string", raw: "lean.Object", zero: `""`}, nil
	case "ByteArray":
		if ir != "object" {
			return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
		}
		return boundType{kind: kindByteArray, public: "[]byte", raw: "lean.Object", zero: "nil"}, nil
	}
	if r.dupTypes[ty.Name] {
		return boundType{}, fmt.Errorf("duplicate type definition %s", ty.Name)
	}
	td, ok := r.typeDefs[ty.Name]
	if !ok {
		return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
	}
	st, err := r.resolveStruct(td, ir)
	if err != nil {
		return boundType{}, err
	}
	return boundType{kind: kindStruct, public: st.goName, raw: "lean.Object", zero: st.goName + "{}", st: st}, nil
}

func (r *resolver) resolveStruct(td compiler.TypeDef, ir string) (*boundStruct, error) {
	if ir != "object" {
		return nil, fmt.Errorf("unsupported structure %s with IR %q", td.Name, ir)
	}
	if st, ok := r.structsByLean[td.Name]; ok {
		return st, nil
	}
	if !td.Structure {
		return nil, fmt.Errorf("unsupported type %s: not a structure", td.Name)
	}
	if td.Params != 0 {
		return nil, fmt.Errorf("unsupported structure %s: parameterized", td.Name)
	}
	if td.Indices != 0 {
		return nil, fmt.Errorf("unsupported structure %s: indexed", td.Name)
	}
	if td.Recursive {
		return nil, fmt.Errorf("unsupported structure %s: recursive", td.Name)
	}
	if td.Trivial != nil {
		return nil, fmt.Errorf("unsupported structure %s: trivial single-field representation", td.Name)
	}
	if td.IR != "object" {
		return nil, fmt.Errorf("unsupported structure %s: IR %q is not object", td.Name, td.IR)
	}
	if len(td.Ctors) != 1 {
		return nil, fmt.Errorf("unsupported structure %s: has %d constructors", td.Name, len(td.Ctors))
	}
	ctor := td.Ctors[0]
	if ctor.Ctor.Cidx != 0 {
		return nil, fmt.Errorf("unsupported structure %s: constructor index %d is not 0", td.Name, ctor.Ctor.Cidx)
	}
	if ctor.Ctor.Size != 0 {
		return nil, fmt.Errorf("unsupported structure %s: has %d object fields", td.Name, ctor.Ctor.Size)
	}
	if ctor.Ctor.USize != 0 {
		return nil, fmt.Errorf("unsupported structure %s: has %d usize fields", td.Name, ctor.Ctor.USize)
	}
	if ctor.Ctor.SSize <= 0 {
		return nil, fmt.Errorf("unsupported structure %s: empty scalar payload", td.Name)
	}
	maxScalarSize := liblean.Unbox(liblean.GetMaxCtorScalarsSize(0))
	if uint64(ctor.Ctor.SSize) > maxScalarSize {
		return nil, fmt.Errorf("unsupported structure %s: scalar size %d exceeds maximum %d", td.Name, ctor.Ctor.SSize, maxScalarSize)
	}
	if len(ctor.Fields) == 0 {
		return nil, fmt.Errorf("unsupported structure %s: no fields", td.Name)
	}
	if ctor.Arity != 0 && ctor.Arity != len(ctor.Fields) {
		return nil, fmt.Errorf("unsupported structure %s: arity %d does not match %d fields", td.Name, ctor.Arity, len(ctor.Fields))
	}

	short := td.Name[strings.LastIndexByte(td.Name, '.')+1:]
	if !ident.MatchString(short) {
		return nil, fmt.Errorf("invalid structure name %q", td.Name)
	}
	goName := strings.ToUpper(short[:1]) + short[1:]
	if goName == "Bindings" || goName == "Open" {
		return nil, fmt.Errorf("structure %s collides with reserved Go name %s", td.Name, goName)
	}
	if prev, ok := r.structsByGo[goName]; ok && prev.leanName != td.Name {
		return nil, fmt.Errorf("duplicate Go type name %s for %s and %s", goName, prev.leanName, td.Name)
	}

	type byteRange struct{ start, end int }
	ranges := make([]byteRange, 0, len(ctor.Fields))
	seenFields := make(map[string]bool, len(ctor.Fields))
	fields := make([]boundField, 0, len(ctor.Fields))
	for _, f := range ctor.Fields {
		if f.Layout.Kind != "scalar" {
			return nil, fmt.Errorf("unsupported structure %s field %s: layout %q is not scalar", td.Name, f.Name, f.Layout.Kind)
		}
		if f.Type.Kind != "const" || len(f.Type.Args) != 0 {
			return nil, fmt.Errorf("unsupported structure %s field %s: unsupported type %s", td.Name, f.Name, f.Type)
		}
		spec, ok := scalarSpecs[f.Type.Name]
		if !ok {
			return nil, fmt.Errorf("unsupported structure %s field %s: unsupported type %s", td.Name, f.Name, f.Type)
		}
		if f.Layout.Type != spec.ir || f.Layout.Size != spec.size {
			return nil, fmt.Errorf("unsupported structure %s field %s: layout (%s, %d) does not match %s", td.Name, f.Name, f.Layout.Type, f.Layout.Size, f.Type.Name)
		}
		if f.Layout.Offset < 0 || f.Layout.Offset > ctor.Ctor.SSize-f.Layout.Size {
			return nil, fmt.Errorf("unsupported structure %s field %s: offset %d..%d out of bounds for scalar size %d", td.Name, f.Name, f.Layout.Offset, f.Layout.Offset+f.Layout.Size, ctor.Ctor.SSize)
		}
		if !ident.MatchString(f.Name) {
			return nil, fmt.Errorf("unsupported structure %s: invalid field name %q", td.Name, f.Name)
		}
		goField := strings.ToUpper(f.Name[:1]) + f.Name[1:]
		if seenFields[goField] {
			return nil, fmt.Errorf("structure %s: duplicate Go field name %s", td.Name, goField)
		}
		seenFields[goField] = true
		ranges = append(ranges, byteRange{start: f.Layout.Offset, end: f.Layout.Offset + f.Layout.Size})
		fields = append(fields, boundField{
			leanName: f.Name,
			goName:   goField,
			spec:     spec,
			offset:   uint32(f.Layout.Offset),
		})
	}
	slices.SortFunc(ranges, func(a, b byteRange) int {
		if c := cmp.Compare(a.start, b.start); c != 0 {
			return c
		}
		return cmp.Compare(a.end, b.end)
	})
	for i := 1; i < len(ranges); i++ {
		if ranges[i].start < ranges[i-1].end {
			return nil, fmt.Errorf("unsupported structure %s: overlapping scalar fields", td.Name)
		}
	}
	for _, f := range ctor.Fields {
		if f.Layout.Offset%f.Layout.Size != 0 {
			return nil, fmt.Errorf("unsupported structure %s field %s: offset %d is not %d-byte aligned", td.Name, f.Name, f.Layout.Offset, f.Layout.Size)
		}
	}

	st := &boundStruct{
		leanName: td.Name,
		goName:   goName,
		ssize:    uint32(ctor.Ctor.SSize),
		fields:   fields,
	}
	r.structsByLean[td.Name] = st
	r.structsByGo[goName] = st
	return st, nil
}

// Generate emits wrappers for direct exports of the inspected root.
func Generate(pkg string, r *compiler.Record) ([]byte, error) {
	if !token.IsIdentifier(pkg) || pkg == "_" || !module.MatchString(r.Root) {
		return nil, fmt.Errorf("invalid package or module name")
	}
	if r.Profile.Release != liblean.HeaderRelease || r.Profile.Revision != liblean.HeaderCommit {
		return nil, fmt.Errorf("bindings require %s", liblean.HeaderRelease)
	}
	d, err := r.Decode()
	if err != nil {
		return nil, err
	}
	decls := map[string]compiler.Decl{}
	for _, x := range d.Decls {
		decls[x.Name] = x
	}
	res := newResolver(d.Types)
	var fields, body bytes.Buffer
	seen := map[string]bool{}
	for _, x := range d.Exports {
		if x.Module != d.Root {
			continue
		}
		short := x.Decl[strings.LastIndexByte(x.Decl, '.')+1:]
		if !ident.MatchString(short) || !ident.MatchString(x.Export) {
			return nil, fmt.Errorf("invalid export %q for %s", x.Export, x.Decl)
		}
		name := strings.ToUpper(short[:1]) + short[1:]
		if seen[name] {
			return nil, fmt.Errorf("duplicate Go name %s", name)
		}
		seen[name] = true
		for _, p := range d.Policy {
			if p.Decl == x.Decl {
				return nil, fmt.Errorf("%s: %s", x.Decl, p.Reason)
			}
		}
		ir, ok := decls[x.Decl]
		if !ok || ir.Extern || len(ir.Params) != len(x.Params) {
			return nil, fmt.Errorf("%s: missing code or incompatible arity", x.Decl)
		}
		// Lean emits a nullary definition as data, not a C function.
		if len(ir.Params) == 0 {
			return nil, fmt.Errorf("%s: cannot bind a nullary export as a function", x.Decl)
		}
		if err := emit(res, &fields, &body, name, x, ir); err != nil {
			return nil, fmt.Errorf("%s: %w", x.Decl, err)
		}
	}
	if len(seen) == 0 {
		return nil, fmt.Errorf("no exports in %s", d.Root)
	}
	var structDecls bytes.Buffer
	if len(res.structsByGo) > 0 {
		names := make([]string, 0, len(res.structsByGo))
		for name := range res.structsByGo {
			names = append(names, name)
		}
		slices.Sort(names)
		for _, name := range names {
			st := res.structsByGo[name]
			fmt.Fprintf(&structDecls, "\n\n// %s represents Lean structure %s.\ntype %s struct {\n", st.goName, st.leanName, st.goName)
			for _, f := range st.fields {
				fmt.Fprintf(&structDecls, "%s %s\n", f.goName, f.spec.public)
			}
			fmt.Fprint(&structDecls, "}")
		}
	}
	src := fmt.Sprintf(`// Code generated by golean bind from %s (%s). DO NOT EDIT.
// A Lean panic can return a default value without a Go error.
// Direct calls cannot be interrupted.

package %s
import (
"context"
"fmt"
"github.com/tmc/golean"
"github.com/tmc/golean/liblean"
"github.com/tmc/golean/toolchain"
)

// Bindings calls the initialized Lean module. Obtain it with Open.
type Bindings struct{
%s
}%s

// Open loads the matching runtime and initializes the trusted module once.
// The library must be built from the same Lean source as these bindings.
func Open(ctx context.Context,path string)(*Bindings,error){
	if liblean.HeaderCommit!=%q{return nil,fmt.Errorf("regenerate bindings for the selected Lean revision")}
	tc,err:=toolchain.Open(ctx,%q)
	if err!=nil{return nil,err}
	if _,err:=tc.CheckRuntime();err!=nil{return nil,err}
	if err:=lean.Load(tc.RuntimePath());err!=nil{return nil,err}
	lib,err:=lean.Open(path)
	if err!=nil{return nil,err}
	b:=new(Bindings)
%s
	if err:=lean.Initialize(lean.Module{Library:lib,Name:%q});err!=nil{return nil,err}
	return b,nil
}
`, d.Root, r.Profile.Release, pkg, fields.String(), structDecls.String(), r.Profile.Revision, r.Profile.Release, body.String(), strings.ReplaceAll(d.Root, ".", "_"))
	return format.Source([]byte(src + res.helpers()))
}

func emitCleanup(buf *bytes.Buffer, owned []string) {
	for _, v := range owned {
		fmt.Fprintf(buf, "lean.Dec(%s)\n", v)
	}
}

func emit(res *resolver, fields, body *bytes.Buffer, name string, x compiler.Export, ir compiler.Decl) error {
	ret, err := res.result(x.Ret, ir.Type)
	if err != nil {
		return fmt.Errorf("result: %w", err)
	}
	var public, raw, args, owned []string
	var convert bytes.Buffer
	for i, p := range x.Params {
		s, err := res.resolve(p.Type, ir.Params[i].Ty)
		if err != nil {
			return fmt.Errorf("parameter %d (%s): %w", i+1, p.Name, err)
		}
		a := fmt.Sprintf("a%d", i)
		public = append(public, a+" "+s.public)
		raw = append(raw, s.raw)
		switch s.kind {
		case kindString:
			fmt.Fprintf(&convert, "v%d,err:=lean.NewString(%s)\nif err!=nil{\n", i, a)
			emitCleanup(&convert, owned)
			fmt.Fprintf(&convert, "return %s,err}\n", ret.zero)
			a = fmt.Sprintf("v%d", i)
			owned = append(owned, a)
		case kindByteArray:
			fmt.Fprintf(&convert, "v%d,err:=lean.NewByteArray(%s)\nif err!=nil{\n", i, a)
			emitCleanup(&convert, owned)
			fmt.Fprintf(&convert, "return %s,err}\n", ret.zero)
			a = fmt.Sprintf("v%d", i)
			owned = append(owned, a)
		case kindArrayUInt64, kindArrayString:
			box := "liblean.BoxUint64"
			if s.kind == kindArrayString {
				box = "lean.NewString"
			}
			fmt.Fprintf(&convert, "v%d,err:=newArray(%s,%s)\nif err!=nil{\n", i, a, box)
			emitCleanup(&convert, owned)
			fmt.Fprintf(&convert, "return %s,err}\n", ret.zero)
			a = fmt.Sprintf("v%d", i)
			owned = append(owned, a)
		case kindOptionUInt64:
			fmt.Fprintf(&convert, "var v%d lean.Object\nif %s==nil{\nv%d=lean.Box(0)\n}else{\n", i, a, i)
			fmt.Fprintf(&convert, "box%d,err:=liblean.BoxUint64(*%s)\nif err!=nil{\n", i, a)
			emitCleanup(&convert, owned)
			fmt.Fprintf(&convert, "return %s,err}\n", ret.zero)
			fmt.Fprintf(&convert, "ctor%d,err:=liblean.AllocCtor(1,1,0)\nif err!=nil{\nlean.Dec(box%d)\n", i, i)
			emitCleanup(&convert, owned)
			fmt.Fprintf(&convert, "return %s,err}\n", ret.zero)
			fmt.Fprintf(&convert, "liblean.CtorSet(ctor%d,0,box%d)\nv%d=ctor%d\n}\n", i, i, i, i)
			a = fmt.Sprintf("v%d", i)
			owned = append(owned, a)
		case kindStruct:
			st := s.st
			fmt.Fprintf(&convert, "v%d,err:=liblean.AllocCtor(0,0,%d)\nif err!=nil{\n", i, st.ssize)
			emitCleanup(&convert, owned)
			fmt.Fprintf(&convert, "return %s,err}\n", ret.zero)
			for j, f := range st.fields {
				if f.spec.public == "bool" {
					fmt.Fprintf(&convert, "var v%df%d uint8\nif %s.%s{v%df%d=1}\nliblean.%s(v%d,%d,v%df%d)\n", i, j, a, f.goName, i, j, f.spec.setter, i, f.offset, i, j)
				} else {
					fmt.Fprintf(&convert, "liblean.%s(v%d,%d,%s.%s)\n", f.spec.setter, i, f.offset, a, f.goName)
				}
			}
			a = fmt.Sprintf("v%d", i)
			owned = append(owned, a)
		case kindBool:
			fmt.Fprintf(&convert, "var v%d uint8\nif %s{v%d=1}\n", i, a, i)
			a = fmt.Sprintf("v%d", i)
		}
		args = append(args, a)
	}
	sig := fmt.Sprintf("func(%s)(%s,error)", strings.Join(public, ","), ret.public)
	fmt.Fprintf(fields, "// %s calls %s.\n%s %s\n", name, x.Decl, name, sig)
	fmt.Fprintf(body, "var call%s func(%s)%s\nif err:=lib.Func(&call%s,%q);err!=nil{return nil,err}\n", name, strings.Join(raw, ","), ret.raw, name, x.Export)
	fmt.Fprintf(body, "b.%s=%s{\n%sresult:=call%s(%s)\n", name, sig, convert.String(), name, strings.Join(args, ","))
	if ret.except || ret.kind == kindArrayUInt64 || ret.kind == kindArrayString {
		fmt.Fprintf(body, "if result==0{return %s,fmt.Errorf(\"unexpected null result\")}\ndefer lean.Dec(result)\n", ret.zero)
		value := "result"
		if ret.except {
			fmt.Fprintf(body, "payload,err:=readExcept(result)\nif err!=nil{return %s,err}\n", ret.zero)
			value = "payload"
		}
		switch ret.kind {
		case kindArrayUInt64:
			fmt.Fprintf(body, "return readArray(%s,readUInt64)}\n", value)
		case kindArrayString:
			fmt.Fprintf(body, "return readArray(%s,readString)}\n", value)
		case kindScalar:
			fmt.Fprintln(body, "return readUInt64(payload)}")
		case kindString:
			fmt.Fprintln(body, "return readString(payload)}")
		case kindByteArray:
			fmt.Fprintln(body, "return lean.ByteArray(payload)}")
		default:
			return fmt.Errorf("unsupported boxed result %s", x.Ret)
		}
		return nil
	}
	switch ret.kind {
	case kindString:
		fmt.Fprintln(body, "defer lean.Dec(result);return lean.String(result),nil}")
	case kindByteArray:
		fmt.Fprintln(body, `if result==0{return nil,fmt.Errorf("unexpected null ByteArray object")}`)
		fmt.Fprintln(body, "defer lean.Dec(result);return lean.ByteArray(result)}")
	case kindOptionUInt64:
		body.WriteString("if result==0{return nil,fmt.Errorf(\"unexpected null Option object\")}\n")
		body.WriteString("defer lean.Dec(result)\n")
		body.WriteString("if lean.IsScalar(result){if tag:=lean.Unbox(result);tag!=0{return nil,fmt.Errorf(\"unexpected Option scalar tag %d\",tag)};return nil,nil}\n")
		body.WriteString("if lean.Tag(result)!=1||liblean.CtorNumObjs(result)!=1{return nil,fmt.Errorf(\"unexpected Option object layout\")}\n")
		body.WriteString("inner:=lean.Field(result,0)\n")
		body.WriteString("if inner==0||lean.IsScalar(inner)||lean.Tag(inner)!=0||liblean.CtorNumObjs(inner)!=0{return nil,fmt.Errorf(\"unexpected Option UInt64 payload layout\")}\n")
		body.WriteString("v:=liblean.UnboxUint64(inner);return &v,nil}\n")
	case kindStruct:
		st := ret.st
		fmt.Fprintf(body, "if result==0{return %s{},fmt.Errorf(\"unexpected null %s object\")}\n", st.goName, st.goName)
		fmt.Fprintln(body, "defer lean.Dec(result)")
		fmt.Fprintf(body, "if lean.IsScalar(result)||lean.Tag(result)!=0||liblean.CtorNumObjs(result)!=0{return %s{},fmt.Errorf(\"unexpected %s object layout\")}\n", st.goName, st.goName)
		fmt.Fprintf(body, "var out %s\n", st.goName)
		for j, f := range st.fields {
			if f.spec.public == "bool" {
				fmt.Fprintf(body, "bf%d:=liblean.%s(result,%d)\nif bf%d>1{return %s{},fmt.Errorf(\"unexpected Bool value %%d in %s.%s\",bf%d)}\nout.%s=bf%d!=0\n", j, f.spec.getter, f.offset, j, st.goName, st.goName, f.goName, j, f.goName, j)
			} else {
				fmt.Fprintf(body, "out.%s=liblean.%s(result,%d)\n", f.goName, f.spec.getter, f.offset)
			}
		}
		fmt.Fprintln(body, "return out,nil}")
	case kindBool:
		fmt.Fprintln(body, "return result!=0,nil}")
	default:
		fmt.Fprintln(body, "return result,nil}")
	}
	return nil
}
