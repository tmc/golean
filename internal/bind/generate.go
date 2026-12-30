// Package bind generates checked Go signatures for a Lean export ABI.
package bind

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"go/format"
	"go/token"
	"regexp"
	"slices"
	"strings"

	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/liblean"
)

var module = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9]*(\.[A-Za-z][A-Za-z0-9]*)*$`)
var ident = regexp.MustCompile(`^[a-zA-Z][a-zA-Z0-9_]*$`)

type boundExport struct {
	goName     string
	decl       string
	exportSym  string
	params     []boundParam
	res        resultSpec
	publicArgs []string
	rawArgs    []string
	retSig     string
	retZero    string
	isUnitRet  bool
}

type boundParam struct {
	goArg  string
	name   string
	bt     boundType
	cIndex int
}

type manifestData struct {
	Root     string            `json:"root"`
	Release  string            `json:"release"`
	Revision string            `json:"revision"`
	Exports  []manifestExport  `json:"exports"`
	Types    []manifestTypeDef `json:"types"`
}

type manifestExport struct {
	Decl   string          `json:"decl"`
	Export string          `json:"export"`
	Params []manifestParam `json:"params"`
	Ret    manifestTypeSig `json:"ret"`
}

type manifestParam struct {
	Name string `json:"name"`
	Lean string `json:"lean"`
	IR   string `json:"ir"`
}

type manifestTypeSig struct {
	Lean string `json:"lean"`
	IR   string `json:"ir"`
}

type manifestTypeDef struct {
	Name      string         `json:"name"`
	IR        string         `json:"ir"`
	Structure bool           `json:"structure"`
	Params    int            `json:"params"`
	Indices   int            `json:"indices"`
	Recursive bool           `json:"recursive"`
	Trivial   *int           `json:"trivial"`
	Ctors     []manifestCtor `json:"ctors"`
}

type manifestCtor struct {
	Name   string          `json:"name"`
	Cidx   int             `json:"cidx"`
	Size   int             `json:"size"`
	USize  int             `json:"usize"`
	SSize  int             `json:"ssize"`
	Fields []manifestField `json:"fields"`
}

type manifestField struct {
	Name       string `json:"name"`
	Lean       string `json:"lean"`
	LayoutKind string `json:"layout_kind"`
	Index      int    `json:"index"`
	Size       int    `json:"size"`
	Offset     int    `json:"offset"`
	IR         string `json:"ir"`
}

// Generate emits checked direct and isolated Go wrappers for direct exports of
// the inspected root module.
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
	decls := make(map[string]compiler.Decl, len(d.Decls))
	for _, x := range d.Decls {
		decls[x.Name] = x
	}
	policy := make(map[string]string, len(d.Policy))
	for _, p := range d.Policy {
		policy[p.Decl] = p.Reason
	}
	res := newResolver(d.Types)

	var exports []boundExport
	var mExports []manifestExport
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
		if reason, blocked := policy[x.Decl]; blocked {
			return nil, fmt.Errorf("%s: %s", x.Decl, reason)
		}
		ir, ok := decls[x.Decl]
		if !ok || ir.Extern || len(ir.Params) != len(x.Params) {
			return nil, fmt.Errorf("%s: missing code or incompatible arity", x.Decl)
		}
		// Lean emits a nullary definition as data, not a C function.
		if len(ir.Params) == 0 {
			return nil, fmt.Errorf("%s: cannot bind a nullary export as a function", x.Decl)
		}
		exp, mExp, err := resolveExport(res, name, x, ir)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", x.Decl, err)
		}
		exports = append(exports, exp)
		mExports = append(mExports, mExp)
	}
	if len(exports) == 0 {
		return nil, fmt.Errorf("no exports in %s", d.Root)
	}

	mTypes := buildManifestTypes(res)
	mData := manifestData{
		Root:     d.Root,
		Release:  r.Profile.Release,
		Revision: r.Profile.Revision,
		Exports:  mExports,
		Types:    mTypes,
	}
	canonBytes, err := json.Marshal(mData)
	if err != nil {
		return nil, err
	}
	digest := fmt.Sprintf("%x", sha256.Sum256(canonBytes))

	var src bytes.Buffer
	writeHeader(&src, d.Root, r.Profile.Release, pkg, res)
	writeManifest(&src, digest, mData)
	writeTypeDecls(&src, res)
	writeBindingsTypes(&src, exports)
	writeOpenFuncs(&src, d.Root, r.Profile.Release, r.Profile.Revision, exports)
	writeIsolatedFuncs(&src, d.Root, exports)
	src.WriteString(verifySource)
	src.WriteString(isolatedSource)
	src.WriteString(res.helpers())
	writeCodecs(&src, res)
	writeWireHelpers(&src, res)

	formatted, err := format.Source(src.Bytes())
	if err != nil {
		return nil, fmt.Errorf("format generated source: %w\n%s", err, src.String())
	}
	return formatted, nil
}

func canonicalLeanType(t compiler.LeanType) string {
	b, _ := json.Marshal(t)
	return string(b)
}

func resolveExport(res *resolver, goName string, x compiler.Export, ir compiler.Decl) (boundExport, manifestExport, error) {
	ret, err := res.result(x.Ret, ir.Type)
	if err != nil {
		return boundExport{}, manifestExport{}, fmt.Errorf("result: %w", err)
	}
	isIO := ret.mode == resIO
	var params []boundParam
	var publicArgs, rawArgs []string
	var mParams []manifestParam
	argIdx := 0
	for i, p := range x.Params {
		irTy := ir.Params[i].Ty
		mParams = append(mParams, manifestParam{
			Name: p.Name,
			Lean: canonicalLeanType(p.Type),
			IR:   irTy,
		})
		if isIO && isRealWorldParam(p.Type, irTy) {
			continue
		}
		bt, err := res.resolve(p.Type, irTy, false)
		if err != nil {
			return boundExport{}, manifestExport{}, fmt.Errorf("parameter %d (%s): %w", i+1, p.Name, err)
		}
		res.registerWire(bt)
		goArg := fmt.Sprintf("a%d", argIdx)
		argIdx++
		publicArgs = append(publicArgs, goArg+" "+bt.public)
		rawArgs = append(rawArgs, bt.raw)
		params = append(params, boundParam{goArg: goArg, name: p.Name, bt: bt, cIndex: i})
	}
	if !isIO && len(params) == 0 {
		return boundExport{}, manifestExport{}, fmt.Errorf("cannot bind a nullary export as a function")
	}

	isUnitRet := (ret.mode == resIO || ret.mode == resExcept) && ret.val.kind == kindUnit
	retSig := fmt.Sprintf("(%s, error)", ret.val.public)
	if isUnitRet {
		retSig = "error"
	}
	exp := boundExport{
		goName:     goName,
		decl:       x.Decl,
		exportSym:  x.Export,
		params:     params,
		res:        ret,
		publicArgs: publicArgs,
		rawArgs:    rawArgs,
		retSig:     retSig,
		retZero:    ret.val.zero,
		isUnitRet:  isUnitRet,
	}
	mExp := manifestExport{
		Decl:   x.Decl,
		Export: x.Export,
		Params: mParams,
		Ret:    manifestTypeSig{Lean: canonicalLeanType(x.Ret), IR: ir.Type},
	}
	return exp, mExp, nil
}

func buildManifestTypes(res *resolver) []manifestTypeDef {
	names := make([]string, 0, len(res.referencedTypes))
	for name := range res.referencedTypes {
		names = append(names, name)
	}
	slices.Sort(names)
	out := make([]manifestTypeDef, 0, len(names))
	for _, name := range names {
		td := res.referencedTypes[name]
		mt := manifestTypeDef{
			Name:      td.Name,
			IR:        td.IR,
			Structure: td.Structure,
			Params:    td.Params,
			Indices:   td.Indices,
			Recursive: td.Recursive,
			Trivial:   td.Trivial,
		}
		for _, c := range td.Ctors {
			mc := manifestCtor{
				Name:  c.Name,
				Cidx:  c.Ctor.Cidx,
				Size:  c.Ctor.Size,
				USize: c.Ctor.USize,
				SSize: c.Ctor.SSize,
			}
			for _, f := range c.Fields {
				mc.Fields = append(mc.Fields, manifestField{
					Name:       f.Name,
					Lean:       canonicalLeanType(f.Type),
					LayoutKind: f.Layout.Kind,
					Index:      f.Layout.Index,
					Size:       f.Layout.Size,
					Offset:     f.Layout.Offset,
					IR:         f.Layout.Type,
				})
			}
			mt.Ctors = append(mt.Ctors, mc)
		}
		out = append(out, mt)
	}
	return out
}

func writeHeader(buf *bytes.Buffer, root, release, pkg string, res *resolver) {
	fmt.Fprintf(buf, `// Code generated by golean bind from %s (%s). DO NOT EDIT.
// A Lean panic can return a default value without a Go error.
// Direct calls cannot be interrupted.

package %s

import (
	"bufio"
	"context"
	"crypto/rand"
	"encoding/json"
	"errors"
	"fmt"
	"io"
`, root, release, pkg)
	if res.needMath {
		buf.WriteString("\t\"math\"\n")
	}
	if res.needBig {
		buf.WriteString("\t\"math/big\"\n")
	}
	buf.WriteString(`	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"syscall"
	"time"

	"github.com/tmc/golean"
	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/liblean"
	"github.com/tmc/golean/toolchain"
)

`)
}

func writeManifest(buf *bytes.Buffer, digest string, m manifestData) {
	fmt.Fprintf(buf, "// GeneratedABIDigest identifies the Lean export signatures and layouts these bindings expect.\n")
	fmt.Fprintf(buf, "const GeneratedABIDigest = %q\n\n", digest)
	fmt.Fprintf(buf, "// GeneratedSignatureManifest describes the Lean exports and layouts expected by these bindings.\n")
	fmt.Fprintf(buf, "var GeneratedSignatureManifest = SignatureManifest{\n")
	fmt.Fprintf(buf, "\tRoot: %q,\n\tRelease: %q,\n\tRevision: %q,\n\tABIDigest: GeneratedABIDigest,\n", m.Root, m.Release, m.Revision)
	buf.WriteString("\tExports: []ExportSignature{\n")
	for _, e := range m.Exports {
		fmt.Fprintf(buf, "\t\t{Decl: %q, Export: %q, Params: []ParamSignature{\n", e.Decl, e.Export)
		for _, p := range e.Params {
			fmt.Fprintf(buf, "\t\t\t{Name: %q, Lean: %q, IR: %q},\n", p.Name, p.Lean, p.IR)
		}
		fmt.Fprintf(buf, "\t\t}, Ret: TypeSignature{Lean: %q, IR: %q}},\n", e.Ret.Lean, e.Ret.IR)
	}
	buf.WriteString("\t},\n\tTypes: []TypeLayout{\n")
	for _, td := range m.Types {
		trivial := "nil"
		if td.Trivial != nil {
			trivial = fmt.Sprintf("func() *int { v := %d; return &v }()", *td.Trivial)
		}
		fmt.Fprintf(buf, "\t\t{Name: %q, IR: %q, Structure: %t, Params: %d, Indices: %d, Recursive: %t, Trivial: %s, Ctors: []CtorLayout{\n",
			td.Name, td.IR, td.Structure, td.Params, td.Indices, td.Recursive, trivial)
		for _, c := range td.Ctors {
			fmt.Fprintf(buf, "\t\t\t{Name: %q, Cidx: %d, Size: %d, USize: %d, SSize: %d, Fields: []FieldLayout{\n",
				c.Name, c.Cidx, c.Size, c.USize, c.SSize)
			for _, f := range c.Fields {
				fmt.Fprintf(buf, "\t\t\t\t{Name: %q, Lean: %q, LayoutKind: %q, Index: %d, Size: %d, Offset: %d, IR: %q},\n",
					f.Name, f.Lean, f.LayoutKind, f.Index, f.Size, f.Offset, f.IR)
			}
			buf.WriteString("\t\t\t}},\n")
		}
		buf.WriteString("\t\t}},\n")
	}
	buf.WriteString("\t},\n}\n\n")
}

func writeTypeDecls(buf *bytes.Buffer, res *resolver) {
	if res.typedExceptions {
		buf.WriteString(`// ExceptError represents a Lean Except.error payload of type E.
type ExceptError[E any] struct {
	Value E
}

func (e *ExceptError[E]) Error() string {
	return fmt.Sprintf("lean except error: %v", e.Value)
}

`)
	}

	// Enums sorted by Go name.
	if len(res.enumsByLean) > 0 {
		names := make([]string, 0, len(res.enumsByLean))
		byGo := make(map[string]*boundEnum, len(res.enumsByLean))
		for _, en := range res.enumsByLean {
			names = append(names, en.goName)
			byGo[en.goName] = en
		}
		slices.Sort(names)
		for _, name := range names {
			en := byGo[name]
			fmt.Fprintf(buf, "// %s represents Lean enum %s.\ntype %s %s\n\nconst (\n", en.goName, en.leanName, en.goName, en.raw)
			for _, c := range en.ctors {
				fmt.Fprintf(buf, "\t%s %s = %d\n", c.goConst, en.goName, c.cidx)
			}
			buf.WriteString(")\n\n")
			fmt.Fprintf(buf, "// Valid reports whether v is a defined %s constructor.\nfunc (v %s) Valid() bool {\n\tswitch v {\n\tcase ", en.goName, en.goName)
			for i, c := range en.ctors {
				if i > 0 {
					buf.WriteString(", ")
				}
				buf.WriteString(c.goConst)
			}
			buf.WriteString(":\n\t\treturn true\n\tdefault:\n\t\treturn false\n\t}\n}\n\n")
		}
	}

	// Structs sorted by Go name.
	if len(res.structsByLean) > 0 {
		names := make([]string, 0, len(res.structsByLean))
		byGo := make(map[string]*boundStruct, len(res.structsByLean))
		for _, st := range res.structsByLean {
			names = append(names, st.goName)
			byGo[st.goName] = st
		}
		slices.Sort(names)
		for _, name := range names {
			st := byGo[name]
			fmt.Fprintf(buf, "// %s represents Lean structure %s.\ntype %s struct {\n", st.goName, st.leanName, st.goName)
			for _, f := range st.fields {
				fmt.Fprintf(buf, "\t%s %s\n", f.goName, f.bt.public)
			}
			buf.WriteString("}\n\n")
		}
	}

	// Inductives sorted by Go name.
	if len(res.inductivesByLean) > 0 {
		names := make([]string, 0, len(res.inductivesByLean))
		byGo := make(map[string]*boundInductive, len(res.inductivesByLean))
		for _, ind := range res.inductivesByLean {
			names = append(names, ind.goName)
			byGo[ind.goName] = ind
		}
		slices.Sort(names)
		for _, name := range names {
			ind := byGo[name]
			fmt.Fprintf(buf, "// %s represents Lean inductive %s.\ntype %s interface {\n\t%s()\n}\n\n", ind.goName, ind.leanName, ind.goName, ind.method)
			for _, c := range ind.ctors {
				fmt.Fprintf(buf, "// %s represents constructor %s.\ntype %s struct {\n", c.goStruct, c.leanName, c.goStruct)
				for _, f := range c.fields {
					fmt.Fprintf(buf, "\t%s %s\n", f.goName, f.bt.public)
				}
				fmt.Fprintf(buf, "}\n\nfunc (%s) %s() {}\n\n", c.goStruct, ind.method)
			}
		}
	}

	// Prod / Sum types sorted by Go name.
	if len(res.pairsByKey) > 0 {
		names := make([]string, 0, len(res.pairsByKey))
		for name := range res.pairsByKey {
			names = append(names, name)
		}
		slices.Sort(names)
		for _, name := range names {
			p := res.pairsByKey[name]
			if p.isSum {
				fmt.Fprintf(buf, "// %s represents Lean Sum (%s ⊕ %s).\ntype %s struct {\n\tIsRight bool\n\tInl %s\n\tInr %s\n}\n\n",
					p.goName, p.fst.leanName, p.snd.leanName, p.goName, p.fst.public, p.snd.public)
			} else {
				fmt.Fprintf(buf, "// %s represents Lean Prod (%s × %s).\ntype %s struct {\n\tFst %s\n\tSnd %s\n}\n\n",
					p.goName, p.fst.leanName, p.snd.leanName, p.goName, p.fst.public, p.snd.public)
			}
		}
	}
}

func writeBindingsTypes(buf *bytes.Buffer, exports []boundExport) {
	buf.WriteString(`// Bindings calls the initialized Lean module directly in process.
// Obtain it with Open or OpenVerified.
//
// Direct calls cannot be canceled, a Lean panic (such as an out-of-bounds
// array index) returns a default value without a Go error, and an internal
// Lean panic aborts the process. Use OpenIsolated for cancellation and
// panic detection.
type Bindings struct {
`)
	for _, e := range exports {
		fmt.Fprintf(buf, "\t// %s calls %s.\n\t%s func(%s) %s\n", e.goName, e.decl, e.goName, strings.Join(e.publicArgs, ", "), e.retSig)
	}
	buf.WriteString("}\n\n")

	buf.WriteString(`// IsolatedBindings calls the Lean module in an isolated worker process
// started with LEAN_ABORT_ON_PANIC=1. Context cancellation kills the child
// process group and returns ctx.Err(), and a Lean panic aborts the worker and
// returns *lean.IsolatedCallError.
type IsolatedBindings struct {
	client *isolatedClient
`)
	for _, e := range exports {
		args := append([]string{"ctx context.Context"}, e.publicArgs...)
		fmt.Fprintf(buf, "\t// %s calls %s in the isolated worker.\n\t%s func(%s) %s\n", e.goName, e.decl, e.goName, strings.Join(args, ", "), e.retSig)
	}
	buf.WriteString(`}

// Close terminates the isolated worker process and releases resources.
// Close is idempotent and safe to call concurrently.
func (b *IsolatedBindings) Close() error {
	if b == nil || b.client == nil {
		return nil
	}
	return b.client.Close()
}

`)
}

func writeOpenFuncs(buf *bytes.Buffer, root, release, revision string, exports []boundExport) {
	modSym := strings.ReplaceAll(root, ".", "_")
	fmt.Fprintf(buf, `// VerifyLibrary checks that the shared library at libPath matches these
// bindings' inspected Lean signatures, ABI digest, symbols, and .olean/.lean
// freshness in projectDir without initializing the Lean runtime.
func VerifyLibrary(ctx context.Context, libPath, projectDir string) error {
	return verifyLibrary(ctx, libPath, projectDir)
}

// OpenVerified runs VerifyLibrary and, if all checks pass, loads and
// initializes the Lean module once.
func OpenVerified(ctx context.Context, libPath, projectDir string) (*Bindings, error) {
	if err := VerifyLibrary(ctx, libPath, projectDir); err != nil {
		return nil, err
	}
	return Open(ctx, libPath)
}

// Open loads the matching runtime and initializes the trusted module once.
// The library must be built from the same Lean source as these bindings.
func Open(ctx context.Context, path string) (*Bindings, error) {
	if liblean.HeaderCommit != %q {
		return nil, fmt.Errorf("regenerate bindings for the selected Lean revision")
	}
	tc, err := toolchain.Open(ctx, %q)
	if err != nil {
		return nil, err
	}
	if _, err := tc.CheckRuntime(); err != nil {
		return nil, err
	}
	if err := lean.Load(tc.RuntimePath()); err != nil {
		return nil, err
	}
	lib, err := lean.Open(path)
	if err != nil {
		return nil, err
	}
	if err := checkLibraryABIDigest(lib); err != nil {
		return nil, err
	}
	b := new(Bindings)
`, revision, release)

	for _, e := range exports {
		writeDirectBinding(buf, e)
	}

	fmt.Fprintf(buf, `	if err := lean.Initialize(lean.Module{Library: lib, Name: %q}); err != nil {
		return nil, err
	}
	return b, nil
}

`, modSym)
}

func emitErrReturn(buf *bytes.Buffer, e boundExport, errExpr string) {
	if e.isUnitRet {
		fmt.Fprintf(buf, "return %s\n", errExpr)
	} else {
		fmt.Fprintf(buf, "return %s, %s\n", e.retZero, errExpr)
	}
}

func writeDirectBinding(buf *bytes.Buffer, e boundExport) {
	rawRet := e.res.val.raw
	if e.res.mode != resValue {
		rawRet = "lean.Object"
	}
	fmt.Fprintf(buf, "\tvar call%s func(%s) %s\n", e.goName, strings.Join(e.rawArgs, ", "), rawRet)
	fmt.Fprintf(buf, "\tif err := lib.Func(&call%s, %q); err != nil {\n\t\treturn nil, fmt.Errorf(\"%%w: %%v\", ErrSignatureMismatch, err)\n\t}\n", e.goName, e.exportSym)
	fmt.Fprintf(buf, "\tb.%s = func(%s) %s {\n", e.goName, strings.Join(e.publicArgs, ", "), e.retSig)

	var callArgs []string
	var owned []string
	for i, p := range e.params {
		argVar := fmt.Sprintf("v%d", i)
		switch p.bt.kind {
		case kindScalar:
			if p.bt.spec.signed {
				fmt.Fprintf(buf, "\t\t%s := %s(%s)\n", argVar, p.bt.raw, p.goArg)
				callArgs = append(callArgs, argVar)
			} else {
				callArgs = append(callArgs, p.goArg)
			}
		case kindBool:
			fmt.Fprintf(buf, "\t\tvar %s uint8\n\t\tif %s {\n\t\t\t%s = 1\n\t\t}\n", argVar, p.goArg, argVar)
			callArgs = append(callArgs, argVar)
		case kindFloat:
			callArgs = append(callArgs, p.goArg)
		case kindEnum:
			fmt.Fprintf(buf, "\t\tif !%s.Valid() {\n", p.goArg)
			emitDecList(buf, owned)
			buf.WriteString("\t\t\t")
			emitErrReturn(buf, e, fmt.Sprintf("fmt.Errorf(\"invalid %s value %%d\", %s)", p.bt.public, p.goArg))
			fmt.Fprintf(buf, "\t\t}\n\t\t%s := %s(%s)\n", argVar, p.bt.raw, p.goArg)
			callArgs = append(callArgs, argVar)
		default:
			// Heap/boxed lean.Object parameter.
			marshalToObj(buf, p.bt, p.goArg, argVar, owned, e)
			owned = append(owned, argVar)
			callArgs = append(callArgs, argVar)
		}
	}

	fmt.Fprintf(buf, "\t\tresult := call%s(%s)\n", e.goName, strings.Join(callArgs, ", "))

	switch e.res.mode {
	case resIO:
		fmt.Fprintf(buf, "\t\tif result == 0 {\n\t\t\t")
		emitErrReturn(buf, e, `fmt.Errorf("unexpected null IO result")`)
		fmt.Fprintf(buf, "\t\t}\n\t\tv, err := lean.IOResult(result)\n\t\tif err != nil {\n\t\t\t")
		emitErrReturn(buf, e, "err")
		fmt.Fprintf(buf, "\t\t}\n\t\tdefer lean.Dec(v)\n")
		if e.isUnitRet {
			fmt.Fprintf(buf, "\t\tif _, err := readUnit(v); err != nil {\n\t\t\treturn err\n\t\t}\n\t\treturn nil\n")
		} else {
			unmarshalFromObj(buf, e.res.val, "v", e)
		}
	case resExcept:
		fmt.Fprintf(buf, "\t\tif result == 0 {\n\t\t\t")
		emitErrReturn(buf, e, `fmt.Errorf("unexpected null Except result")`)
		fmt.Fprintf(buf, "\t\t}\n\t\tdefer lean.Dec(result)\n")
		if e.res.errType.kind == kindString {
			fmt.Fprintf(buf, "\t\tpayload, err := readExcept(result)\n\t\tif err != nil {\n\t\t\t")
			emitErrReturn(buf, e, "err")
			fmt.Fprintf(buf, "\t\t}\n")
		} else {
			fmt.Fprintf(buf, "\t\tisOk, payload, err := readExceptRaw(result)\n\t\tif err != nil {\n\t\t\t")
			emitErrReturn(buf, e, "err")
			fmt.Fprintf(buf, "\t\t}\n\t\tif !isOk {\n")
			errVal, err := unmarshalExpr(*e.res.errType, "payload", "0")
			if err != nil {
				panic(err)
			}
			fmt.Fprintf(buf, "\t\t\tev, err := %s\n\t\t\tif err != nil {\n\t\t\t\t", errVal)
			emitErrReturn(buf, e, "err")
			fmt.Fprintf(buf, "\t\t\t}\n\t\t\t")
			emitErrReturn(buf, e, fmt.Sprintf("&ExceptError[%s]{Value: ev}", e.res.errType.public))
			fmt.Fprintf(buf, "\t\t}\n")
		}
		if e.isUnitRet {
			fmt.Fprintf(buf, "\t\tif _, err := readUnit(payload); err != nil {\n\t\t\treturn err\n\t\t}\n\t\treturn nil\n")
		} else {
			unmarshalFromObj(buf, e.res.val, "payload", e)
		}
	case resValue:
		switch e.res.val.kind {
		case kindScalar:
			if e.res.val.spec.signed {
				fmt.Fprintf(buf, "\t\treturn %s(result), nil\n", e.res.val.public)
			} else {
				fmt.Fprintf(buf, "\t\treturn result, nil\n")
			}
		case kindBool:
			fmt.Fprintf(buf, "\t\treturn result != 0, nil\n")
		case kindFloat:
			fmt.Fprintf(buf, "\t\treturn result, nil\n")
		case kindEnum:
			fmt.Fprintf(buf, "\t\tout := %s(result)\n\t\tif !out.Valid() {\n\t\t\treturn %s, fmt.Errorf(\"invalid %s value %%d\", out)\n\t\t}\n\t\treturn out, nil\n", e.res.val.public, e.retZero, e.res.val.public)
		default:
			fmt.Fprintf(buf, "\t\tif result == 0 {\n\t\t\t")
			emitErrReturn(buf, e, fmt.Sprintf("fmt.Errorf(\"unexpected null %s result\")", e.res.val.leanName))
			fmt.Fprintf(buf, "\t\t}\n\t\tdefer lean.Dec(result)\n")
			unmarshalFromObj(buf, e.res.val, "result", e)
		}
	}
	buf.WriteString("\t}\n")
}

func emitDecList(buf *bytes.Buffer, owned []string) {
	for _, v := range owned {
		fmt.Fprintf(buf, "\t\t\tlean.Dec(%s)\n", v)
	}
}

func marshalToObj(buf *bytes.Buffer, bt boundType, inExpr, dstVar string, owned []string, e boundExport) {
	expr, infallible := marshalExpr(bt, inExpr, "0")
	if infallible {
		fmt.Fprintf(buf, "\t\t%s := %s\n", dstVar, expr)
		return
	}
	fmt.Fprintf(buf, "\t\t%s, err := %s\n\t\tif err != nil {\n", dstVar, expr)
	emitDecList(buf, owned)
	buf.WriteString("\t\t\t")
	emitErrReturn(buf, e, "err")
	buf.WriteString("\t\t}\n")
}

func unmarshalFromObj(buf *bytes.Buffer, bt boundType, objExpr string, e boundExport) {
	expr, err := unmarshalExpr(bt, objExpr, "0")
	if err != nil {
		panic(err)
	}
	fmt.Fprintf(buf, "\t\treturn %s\n", expr)
}

func marshalExpr(bt boundType, valExpr, depthExpr string) (expr string, infallible bool) {
	switch bt.kind {
	case kindScalar, kindBool, kindFloat:
		if bt.spec.boxExpr != nil {
			return bt.spec.boxExpr(valExpr), true
		}
		if bt.kind == kindBool {
			return fmt.Sprintf("func(b bool) lean.Object { if b { return lean.Box(1) }; return lean.Box(0) }(%s)", valExpr), true
		}
		switch bt.leanName {
		case "UInt64":
			return fmt.Sprintf("liblean.BoxUint64(%s)", valExpr), false
		case "Int64":
			return fmt.Sprintf("lean.BoxInt64(%s)", valExpr), false
		case "Float":
			return fmt.Sprintf("lean.BoxFloat(%s)", valExpr), false
		case "Float32":
			return fmt.Sprintf("lean.BoxFloat32(%s)", valExpr), false
		}
	case kindString:
		return fmt.Sprintf("lean.NewString(%s)", valExpr), false
	case kindByteArray:
		return fmt.Sprintf("lean.NewByteArray(%s)", valExpr), false
	case kindNat:
		return fmt.Sprintf("lean.NewNat(%s)", valExpr), false
	case kindInt:
		return fmt.Sprintf("lean.NewInt(%s)", valExpr), false
	case kindUnit:
		return "lean.Box(0)", true
	case kindEnum:
		return fmt.Sprintf("marshal_%s(%s)", bt.codecKey, valExpr), false
	case kindOption, kindArray, kindList, kindProd, kindSum, kindStruct, kindInductive:
		return fmt.Sprintf("marshal_%s(%s, %s)", bt.codecKey, valExpr, depthExpr), false
	}
	panic(fmt.Sprintf("unhandled marshal kind %v", bt.kind))
}

func unmarshalExpr(bt boundType, objExpr, depthExpr string) (string, error) {
	switch bt.kind {
	case kindScalar, kindBool, kindFloat:
		return fmt.Sprintf("%s(%s)", bt.spec.unboxFn, objExpr), nil
	case kindString:
		return fmt.Sprintf("readString(%s)", objExpr), nil
	case kindByteArray:
		return fmt.Sprintf("lean.ByteArray(%s)", objExpr), nil
	case kindNat:
		return fmt.Sprintf("lean.Nat(%s)", objExpr), nil
	case kindInt:
		return fmt.Sprintf("lean.Int(%s)", objExpr), nil
	case kindUnit:
		return fmt.Sprintf("readUnit(%s)", objExpr), nil
	case kindEnum:
		return fmt.Sprintf("unmarshal_%s(%s)", bt.codecKey, objExpr), nil
	case kindOption, kindArray, kindList, kindProd, kindSum, kindStruct, kindInductive:
		return fmt.Sprintf("unmarshal_%s(%s, %s)", bt.codecKey, objExpr, depthExpr), nil
	}
	return "", fmt.Errorf("unhandled unmarshal kind %v", bt.kind)
}

func writeCodecs(buf *bytes.Buffer, res *resolver) {
	for _, key := range res.codecOrder {
		bt := res.codecs[key]
		switch bt.kind {
		case kindEnum:
			en := bt.en
			fmt.Fprintf(buf, "\nfunc marshal_%s(v %s) (lean.Object, error) {\n\tif !v.Valid() {\n\t\treturn 0, fmt.Errorf(\"invalid %s value %%d\", v)\n\t}\n\treturn lean.Box(uint64(v)), nil\n}\n",
				en.codecKey, en.goName, en.goName)
			fmt.Fprintf(buf, "\nfunc unmarshal_%s(o lean.Object) (%s, error) {\n\tif o == 0 || !lean.IsScalar(o) || lean.Unbox(o) > 0xffff {\n\t\treturn 0, fmt.Errorf(\"unexpected boxed %s layout\")\n\t}\n\tv := %s(lean.Unbox(o))\n\tif !v.Valid() {\n\t\treturn 0, fmt.Errorf(\"invalid %s value %%d\", v)\n\t}\n\treturn v, nil\n}\n",
				en.codecKey, en.goName, en.goName, en.goName, en.goName)

		case kindOption:
			elem := *bt.elem
			mExpr, infallible := marshalExpr(elem, "*v", "depth+1")
			uExpr, _ := unmarshalExpr(elem, "lean.Field(o, 0)", "depth+1")
			fmt.Fprintf(buf, "\nfunc marshal_%s(v %s, depth int) (lean.Object, error) {\n\tif depth > maxCodecDepth {\n\t\treturn 0, fmt.Errorf(\"Lean Option exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tif v == nil {\n\t\treturn lean.Box(0), nil\n\t}\n", bt.codecKey, bt.public)
			if infallible {
				fmt.Fprintf(buf, "\telem := %s\n", mExpr)
			} else {
				fmt.Fprintf(buf, "\telem, err := %s\n\tif err != nil {\n\t\treturn 0, err\n\t}\n", mExpr)
			}
			fmt.Fprintf(buf, "\tc, err := liblean.AllocCtor(1, 1, 0)\n\tif err != nil {\n\t\tlean.Dec(elem)\n\t\treturn 0, err\n\t}\n\tliblean.CtorSet(c, 0, elem)\n\treturn c, nil\n}\n")
			fmt.Fprintf(buf, "\nfunc unmarshal_%s(o lean.Object, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn nil, fmt.Errorf(\"Lean Option exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tif o == 0 {\n\t\treturn nil, fmt.Errorf(\"unexpected null Option object\")\n\t}\n\tif lean.IsScalar(o) {\n\t\tif tag := lean.Unbox(o); tag != 0 {\n\t\t\treturn nil, fmt.Errorf(\"unexpected Option scalar tag %%d\", tag)\n\t\t}\n\t\treturn nil, nil\n\t}\n\tif lean.Tag(o) != 1 || liblean.CtorNumObjs(o) != 1 {\n\t\treturn nil, fmt.Errorf(\"unexpected Option object layout\")\n\t}\n\tv, err := %s\n\tif err != nil {\n\t\treturn nil, err\n\t}\n\treturn &v, nil\n}\n",
				bt.codecKey, bt.public, uExpr)

		case kindArray:
			elem := *bt.elem
			mExpr, infallible := marshalExpr(elem, "x", "depth+1")
			uExpr, _ := unmarshalExpr(elem, "eo", "depth+1")
			fmt.Fprintf(buf, "\nfunc marshal_%s(v %s, depth int) (lean.Object, error) {\n\tif depth > maxCodecDepth {\n\t\treturn 0, fmt.Errorf(\"Lean Array exceeds max depth %%d\", maxCodecDepth)\n\t}\n\treturn newArray(v, func(x %s) (lean.Object, error) {\n", bt.codecKey, bt.public, elem.public)
			if infallible {
				fmt.Fprintf(buf, "\t\treturn %s, nil\n\t})\n}\n", mExpr)
			} else {
				fmt.Fprintf(buf, "\t\treturn %s\n\t})\n}\n", mExpr)
			}
			fmt.Fprintf(buf, "\nfunc unmarshal_%s(o lean.Object, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn nil, fmt.Errorf(\"Lean Array exceeds max depth %%d\", maxCodecDepth)\n\t}\n\treturn readArray(o, func(eo lean.Object) (%s, error) {\n\t\treturn %s\n\t})\n}\n",
				bt.codecKey, bt.public, elem.public, uExpr)

		case kindList:
			elem := *bt.elem
			mExpr, infallible := marshalExpr(elem, "x", "depth+1")
			uExpr, _ := unmarshalExpr(elem, "eo", "depth+1")
			fmt.Fprintf(buf, "\nfunc marshal_%s(v %s, depth int) (lean.Object, error) {\n\tif depth > maxCodecDepth {\n\t\treturn 0, fmt.Errorf(\"Lean List exceeds max depth %%d\", maxCodecDepth)\n\t}\n\treturn newList(v, func(x %s) (lean.Object, error) {\n", bt.codecKey, bt.public, elem.public)
			if infallible {
				fmt.Fprintf(buf, "\t\treturn %s, nil\n\t})\n}\n", mExpr)
			} else {
				fmt.Fprintf(buf, "\t\treturn %s\n\t})\n}\n", mExpr)
			}
			fmt.Fprintf(buf, "\nfunc unmarshal_%s(o lean.Object, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn nil, fmt.Errorf(\"Lean List exceeds max depth %%d\", maxCodecDepth)\n\t}\n\treturn readList(o, func(eo lean.Object) (%s, error) {\n\t\treturn %s\n\t})\n}\n",
				bt.codecKey, bt.public, elem.public, uExpr)

		case kindProd:
			fst, snd := *bt.fst, *bt.snd
			m0, inf0 := marshalExpr(fst, "v.Fst", "depth+1")
			m1, inf1 := marshalExpr(snd, "v.Snd", "depth+1")
			u0, _ := unmarshalExpr(fst, "lean.Field(o, 0)", "depth+1")
			u1, _ := unmarshalExpr(snd, "lean.Field(o, 1)", "depth+1")
			fmt.Fprintf(buf, "\nfunc marshal_%s(v %s, depth int) (lean.Object, error) {\n\tif depth > maxCodecDepth {\n\t\treturn 0, fmt.Errorf(\"Lean Prod exceeds max depth %%d\", maxCodecDepth)\n\t}\n", bt.codecKey, bt.public)
			if inf0 {
				fmt.Fprintf(buf, "\to0 := %s\n", m0)
			} else {
				fmt.Fprintf(buf, "\to0, err := %s\n\tif err != nil {\n\t\treturn 0, err\n\t}\n", m0)
			}
			if inf1 {
				fmt.Fprintf(buf, "\to1 := %s\n", m1)
			} else {
				fmt.Fprintf(buf, "\to1, err := %s\n\tif err != nil {\n\t\tlean.Dec(o0)\n\t\treturn 0, err\n\t}\n", m1)
			}
			fmt.Fprintf(buf, "\tc, err := liblean.AllocCtor(0, 2, 0)\n\tif err != nil {\n\t\tlean.Dec(o0)\n\t\tlean.Dec(o1)\n\t\treturn 0, err\n\t}\n\tliblean.CtorSet(c, 0, o0)\n\tliblean.CtorSet(c, 1, o1)\n\treturn c, nil\n}\n")
			fmt.Fprintf(buf, "\nfunc unmarshal_%s(o lean.Object, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn %s{}, fmt.Errorf(\"Lean Prod exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tif o == 0 || lean.IsScalar(o) || lean.Tag(o) != 0 || liblean.CtorNumObjs(o) != 2 {\n\t\treturn %s{}, fmt.Errorf(\"unexpected %s object layout\")\n\t}\n\tvar out %s\n\tvar err error\n\tif out.Fst, err = %s; err != nil {\n\t\treturn %s{}, err\n\t}\n\tif out.Snd, err = %s; err != nil {\n\t\treturn %s{}, err\n\t}\n\treturn out, nil\n}\n",
				bt.codecKey, bt.public, bt.public, bt.public, bt.public, bt.public, u0, bt.public, u1, bt.public)

		case kindSum:
			fst, snd := *bt.fst, *bt.snd
			m0, inf0 := marshalExpr(fst, "v.Inl", "depth+1")
			m1, inf1 := marshalExpr(snd, "v.Inr", "depth+1")
			u0, _ := unmarshalExpr(fst, "lean.Field(o, 0)", "depth+1")
			u1, _ := unmarshalExpr(snd, "lean.Field(o, 0)", "depth+1")
			fmt.Fprintf(buf, "\nfunc marshal_%s(v %s, depth int) (lean.Object, error) {\n\tif depth > maxCodecDepth {\n\t\treturn 0, fmt.Errorf(\"Lean Sum exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tvar tag uint32\n\tvar elem lean.Object\n\tif !v.IsRight {\n\t\ttag = 0\n", bt.codecKey, bt.public)
			if inf0 {
				fmt.Fprintf(buf, "\t\telem = %s\n", m0)
			} else {
				fmt.Fprintf(buf, "\t\tvar err error\n\t\telem, err = %s\n\t\tif err != nil {\n\t\t\treturn 0, err\n\t\t}\n", m0)
			}
			buf.WriteString("\t} else {\n\t\ttag = 1\n")
			if inf1 {
				fmt.Fprintf(buf, "\t\telem = %s\n", m1)
			} else {
				fmt.Fprintf(buf, "\t\tvar err error\n\t\telem, err = %s\n\t\tif err != nil {\n\t\t\treturn 0, err\n\t\t}\n", m1)
			}
			fmt.Fprintf(buf, "\t}\n\tc, err := liblean.AllocCtor(tag, 1, 0)\n\tif err != nil {\n\t\tlean.Dec(elem)\n\t\treturn 0, err\n\t}\n\tliblean.CtorSet(c, 0, elem)\n\treturn c, nil\n}\n")
			fmt.Fprintf(buf, "\nfunc unmarshal_%s(o lean.Object, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn %s{}, fmt.Errorf(\"Lean Sum exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tif o == 0 || lean.IsScalar(o) || liblean.CtorNumObjs(o) != 1 {\n\t\treturn %s{}, fmt.Errorf(\"unexpected %s object layout\")\n\t}\n\tvar out %s\n\tvar err error\n\tswitch lean.Tag(o) {\n\tcase 0:\n\t\tout.Inl, err = %s\n\tcase 1:\n\t\tout.IsRight = true\n\t\tout.Inr, err = %s\n\tdefault:\n\t\treturn %s{}, fmt.Errorf(\"unexpected %s tag %%d\", lean.Tag(o))\n\t}\n\tif err != nil {\n\t\treturn %s{}, err\n\t}\n\treturn out, nil\n}\n",
				bt.codecKey, bt.public, bt.public, bt.public, bt.public, bt.public, u0, u1, bt.public, bt.public, bt.public)

		case kindStruct:
			st := bt.st
			fmt.Fprintf(buf, "\nfunc marshal_%s(v %s, depth int) (lean.Object, error) {\n\tif depth > maxCodecDepth {\n\t\treturn 0, fmt.Errorf(\"Lean %s exceeds max depth %%d\", maxCodecDepth)\n\t}\n", st.codecKey, st.goName, st.goName)
			writeCtorMarshal(buf, "v", st.goName, 0, st.numObjs, st.ssize, st.fields)
			buf.WriteString("}\n")
			fmt.Fprintf(buf, "\nfunc unmarshal_%s(o lean.Object, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn %s{}, fmt.Errorf(\"Lean %s exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tif o == 0 || lean.IsScalar(o) || lean.Tag(o) != 0 || liblean.CtorNumObjs(o) != %d {\n\t\treturn %s{}, fmt.Errorf(\"unexpected %s object layout\")\n\t}\n",
				st.codecKey, st.goName, st.goName, st.goName, st.numObjs, st.goName, st.goName)
			writeCtorUnmarshal(buf, st.goName, st.goName, st.fields)
			buf.WriteString("}\n")

		case kindInductive:
			ind := bt.ind
			fmt.Fprintf(buf, "\nfunc marshal_%s(v %s, depth int) (lean.Object, error) {\n\tif depth > maxCodecDepth {\n\t\treturn 0, fmt.Errorf(\"Lean %s exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tif v == nil {\n\t\treturn 0, fmt.Errorf(\"nil %s value\")\n\t}\n\tswitch x := v.(type) {\n",
				ind.codecKey, ind.goName, ind.goName, ind.goName)
			for _, c := range ind.ctors {
				fmt.Fprintf(buf, "\tcase %s:\n", c.goStruct)
				if c.numObjs == 0 && c.ssize == 0 {
					fmt.Fprintf(buf, "\t\treturn lean.Box(%d), nil\n", c.cidx)
				} else {
					writeCtorMarshal(buf, "x", c.goStruct, c.cidx, c.numObjs, c.ssize, c.fields)
				}
				fmt.Fprintf(buf, "\tcase *%s:\n\t\tif x == nil {\n\t\t\treturn 0, fmt.Errorf(\"nil *%s value\")\n\t\t}\n", c.goStruct, c.goStruct)
				if c.numObjs == 0 && c.ssize == 0 {
					fmt.Fprintf(buf, "\t\treturn lean.Box(%d), nil\n", c.cidx)
				} else {
					writeCtorMarshal(buf, "(*x)", c.goStruct, c.cidx, c.numObjs, c.ssize, c.fields)
				}
			}
			fmt.Fprintf(buf, "\tdefault:\n\t\treturn 0, fmt.Errorf(\"unexpected %s value %%T\", v)\n\t}\n}\n", ind.goName)

			fmt.Fprintf(buf, "\nfunc unmarshal_%s(o lean.Object, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn nil, fmt.Errorf(\"Lean %s exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tif o == 0 {\n\t\treturn nil, fmt.Errorf(\"unexpected null %s object\")\n\t}\n\tif lean.IsScalar(o) {\n\t\tswitch lean.Unbox(o) {\n",
				ind.codecKey, ind.goName, ind.goName, ind.goName)
			for _, c := range ind.ctors {
				if c.numObjs == 0 && c.ssize == 0 {
					fmt.Fprintf(buf, "\t\tcase %d:\n\t\t\treturn %s{}, nil\n", c.cidx, c.goStruct)
				}
			}
			fmt.Fprintf(buf, "\t\tdefault:\n\t\t\treturn nil, fmt.Errorf(\"unexpected %s scalar tag %%d\", lean.Unbox(o))\n\t\t}\n\t}\n\tswitch lean.Tag(o) {\n", ind.goName)
			for _, c := range ind.ctors {
				if c.numObjs == 0 && c.ssize == 0 {
					continue
				}
				fmt.Fprintf(buf, "\tcase %d:\n\t\tif liblean.CtorNumObjs(o) != %d {\n\t\t\treturn nil, fmt.Errorf(\"unexpected %s object layout\")\n\t\t}\n", c.cidx, c.numObjs, c.goStruct)
				writeCtorUnmarshal(buf, c.goStruct, "nil", c.fields)
			}
			fmt.Fprintf(buf, "\tdefault:\n\t\treturn nil, fmt.Errorf(\"unexpected %s constructor tag %%d\", lean.Tag(o))\n\t}\n}\n", ind.goName)
		}
	}
}

func writeCtorMarshal(buf *bytes.Buffer, srcVar, typeName string, cidx, numObjs, ssize uint32, fields []boundField) {
	// Validate scalar enums before allocating, and marshal all object fields first
	// so AllocCtor never has uninitialized object slots on error.
	for _, f := range fields {
		if !f.isObj && f.enumType != nil {
			fmt.Fprintf(buf, "\tif !%s.%s.Valid() {\n\t\treturn 0, fmt.Errorf(\"invalid %s.%s value %%d\", %s.%s)\n\t}\n",
				srcVar, f.goName, typeName, f.goName, srcVar, f.goName)
		}
	}
	var objVars []string
	var objIndices []uint32
	for i, f := range fields {
		if !f.isObj {
			continue
		}
		ov := fmt.Sprintf("obj%d", i)
		mExpr, infallible := marshalExpr(f.bt, srcVar+"."+f.goName, "depth+1")
		if infallible {
			fmt.Fprintf(buf, "\t%s := %s\n", ov, mExpr)
		} else {
			fmt.Fprintf(buf, "\t%s, err := %s\n\tif err != nil {\n", ov, mExpr)
			for _, prev := range objVars {
				fmt.Fprintf(buf, "\t\tlean.Dec(%s)\n", prev)
			}
			buf.WriteString("\t\treturn 0, err\n\t}\n")
		}
		objVars = append(objVars, ov)
		objIndices = append(objIndices, f.objIndex)
	}
	fmt.Fprintf(buf, "\tc, err := liblean.AllocCtor(%d, %d, %d)\n\tif err != nil {\n", cidx, numObjs, ssize)
	for _, ov := range objVars {
		fmt.Fprintf(buf, "\t\tlean.Dec(%s)\n", ov)
	}
	buf.WriteString("\t\treturn 0, err\n\t}\n")
	for i, ov := range objVars {
		fmt.Fprintf(buf, "\tliblean.CtorSet(c, %d, %s)\n", objIndices[i], ov)
	}
	for i, f := range fields {
		if f.isObj {
			continue
		}
		switch {
		case f.scalarSpec.isBool:
			fmt.Fprintf(buf, "\tvar s%d uint8\n\tif %s.%s {\n\t\ts%d = 1\n\t}\n\tliblean.%s(c, %d, s%d)\n",
				i, srcVar, f.goName, i, f.scalarSpec.setter, f.offset, i)
		case f.scalarSpec.signed || f.enumType != nil:
			fmt.Fprintf(buf, "\tliblean.%s(c, %d, %s(%s.%s))\n",
				f.scalarSpec.setter, f.offset, f.scalarSpec.raw, srcVar, f.goName)
		default:
			fmt.Fprintf(buf, "\tliblean.%s(c, %d, %s.%s)\n",
				f.scalarSpec.setter, f.offset, srcVar, f.goName)
		}
	}
	buf.WriteString("\treturn c, nil\n")
}

func writeCtorUnmarshal(buf *bytes.Buffer, structType, errZero string, fields []boundField) {
	if errZero == "nil" {
		fmt.Fprintf(buf, "\tvar out %s\n", structType)
	} else {
		fmt.Fprintf(buf, "\tvar out %s\n", structType)
	}
	errRet := errZero
	if errZero != "nil" {
		errRet = errZero + "{}"
	}
	for i, f := range fields {
		if f.isObj {
			uExpr, _ := unmarshalExpr(f.bt, fmt.Sprintf("lean.Field(o, %d)", f.objIndex), "depth+1")
			fmt.Fprintf(buf, "\t{\n\t\tv, err := %s\n\t\tif err != nil {\n\t\t\treturn %s, err\n\t\t}\n\t\tout.%s = v\n\t}\n",
				uExpr, errRet, f.goName)
			continue
		}
		switch {
		case f.scalarSpec.isBool:
			fmt.Fprintf(buf, "\tbf%d := liblean.%s(o, %d)\n\tif bf%d > 1 {\n\t\treturn %s, fmt.Errorf(\"unexpected Bool value %%d in %s.%s\", bf%d)\n\t}\n\tout.%s = bf%d != 0\n",
				i, f.scalarSpec.getter, f.offset, i, errRet, structType, f.goName, i, f.goName, i)
		case f.enumType != nil:
			fmt.Fprintf(buf, "\tev%d := %s(liblean.%s(o, %d))\n\tif !ev%d.Valid() {\n\t\treturn %s, fmt.Errorf(\"invalid %s value %%d in %s.%s\", ev%d)\n\t}\n\tout.%s = ev%d\n",
				i, f.bt.public, f.scalarSpec.getter, f.offset, i, errRet, f.bt.public, structType, f.goName, i, f.goName, i)
		case f.scalarSpec.signed:
			fmt.Fprintf(buf, "\tout.%s = %s(liblean.%s(o, %d))\n",
				f.goName, f.scalarSpec.public, f.scalarSpec.getter, f.offset)
		default:
			fmt.Fprintf(buf, "\tout.%s = liblean.%s(o, %d)\n",
				f.goName, f.scalarSpec.getter, f.offset)
		}
	}
	buf.WriteString("\treturn out, nil\n")
}

func writeIsolatedFuncs(buf *bytes.Buffer, root string, exports []boundExport) {
	// OpenIsolated
	buf.WriteString(`// OpenIsolated starts a child worker process with LEAN_ABORT_ON_PANIC=1
// and returns bindings that execute calls in that isolated process.
func OpenIsolated(ctx context.Context, libPath string, opts ...IsolatedOption) (*IsolatedBindings, error) {
	client, err := startIsolatedClient(ctx, libPath, opts...)
	if err != nil {
		return nil, err
	}
	ib := &IsolatedBindings{client: client}
`)
	for _, e := range exports {
		args := append([]string{"ctx context.Context"}, e.publicArgs...)
		fmt.Fprintf(buf, "\tib.%s = func(%s) %s {\n", e.goName, strings.Join(args, ", "), e.retSig)
		fmt.Fprintf(buf, "\t\tvar rawArgs []json.RawMessage\n")
		for _, p := range e.params {
			toW, canErr := toWireExpr(p.bt, p.goArg, "0")
			if canErr {
				fmt.Fprintf(buf, "\t\tw%s, err := %s\n\t\tif err != nil {\n\t\t\t", p.goArg, toW)
				emitErrReturn(buf, e, "err")
				fmt.Fprintf(buf, "\t\t}\n\t\tb%s, err := json.Marshal(w%s)\n", p.goArg, p.goArg)
			} else {
				fmt.Fprintf(buf, "\t\tb%s, err := json.Marshal(%s)\n", p.goArg, toW)
			}
			fmt.Fprintf(buf, "\t\tif err != nil {\n\t\t\t")
			emitErrReturn(buf, e, "err")
			fmt.Fprintf(buf, "\t\t}\n\t\trawArgs = append(rawArgs, b%s)\n", p.goArg)
		}
		fmt.Fprintf(buf, "\t\tresp, err := client.call(ctx, %q, rawArgs)\n\t\tif err != nil {\n\t\t\t", e.exportSym)
		emitErrReturn(buf, e, "err")
		fmt.Fprintf(buf, "\t\t}\n\t\tif !resp.OK {\n\t\t\tswitch resp.Kind {\n\t\t\tcase \"io\":\n\t\t\t\t")
		emitErrReturn(buf, e, "&lean.Error{Message: resp.Err}")
		if e.res.mode == resExcept && e.res.errType.kind != kindString {
			et := *e.res.errType
			fmt.Fprintf(buf, "\t\t\tcase \"except_typed\":\n\t\t\t\tvar we %s\n\t\t\t\tif err := json.Unmarshal(resp.ExceptVal, &we); err != nil {\n\t\t\t\t\t", et.wireType)
			emitErrReturn(buf, e, "err")
			fmt.Fprintf(buf, "\t\t\t\t}\n\t\t\t\tev, err := %s\n\t\t\t\tif err != nil {\n\t\t\t\t\t", fromWireExpr(et, "we", "0"))
			emitErrReturn(buf, e, "err")
			fmt.Fprintf(buf, "\t\t\t\t}\n\t\t\t\t")
			emitErrReturn(buf, e, fmt.Sprintf("&ExceptError[%s]{Value: ev}", et.public))
		}
		fmt.Fprintf(buf, "\t\t\tdefault:\n\t\t\t\t")
		emitErrReturn(buf, e, "errors.New(resp.Err)")
		fmt.Fprintf(buf, "\t\t\t}\n\t\t}\n")
		if e.isUnitRet {
			buf.WriteString("\t\treturn nil\n")
		} else {
			fmt.Fprintf(buf, "\t\tvar wr %s\n\t\tif err := json.Unmarshal(resp.Result, &wr); err != nil {\n\t\t\treturn %s, err\n\t\t}\n\t\treturn %s\n",
				e.res.val.wireType, e.retZero, fromWireExpr(e.res.val, "wr", "0"))
		}
		buf.WriteString("\t}\n")
	}
	buf.WriteString("\treturn ib, nil\n}\n\n")

	// ServeIsolatedIfRequested
	buf.WriteString(`// ServeIsolatedIfRequested checks whether this process was launched by
// OpenIsolated as a worker process and, if so, serves requests on stdio until
// EOF or error. Call it explicitly from main() or TestMain(m), never from init().
func ServeIsolatedIfRequested() bool {
	if os.Getenv("GOLEAN_ISOLATED_DEPTH") == "" || !slices.Contains(os.Args[1:], "-golean-isolated-worker") {
		return false
	}
	libPath := os.Getenv("GOLEAN_ISOLATED_LIB")
	if err := ServeIsolated(context.Background(), libPath, os.Stdin, os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
	return true
}

// ServeIsolated opens libPath and serves isolated call requests on in/out.
func ServeIsolated(ctx context.Context, libPath string, in io.Reader, out io.Writer) error {
	nonce := os.Getenv("GOLEAN_ISOLATED_NONCE")
	writeHello := func(err error) {
		h := isolatedHello{
			GoleanIsolated: true,
			Nonce:          nonce,
			Digest:         GeneratedABIDigest,
		}
		if err != nil {
			h.Error = err.Error()
			h.SignatureMismatch = errors.Is(err, ErrSignatureMismatch)
		}
		b, _ := json.Marshal(h)
		_, _ = out.Write(append(b, '\n'))
	}
	if want := os.Getenv("GOLEAN_ISOLATED_DIGEST"); want != "" && want != GeneratedABIDigest {
		err := fmt.Errorf("%w: worker ABI digest %q does not match requested %q", ErrSignatureMismatch, GeneratedABIDigest, want)
		writeHello(err)
		return err
	}
	b, err := Open(ctx, libPath)
	if err != nil {
		writeHello(err)
		return err
	}
	writeHello(nil)

	r := bufio.NewReader(in)
	for {
		if err := ctx.Err(); err != nil {
			return err
		}
		line, err := r.ReadBytes('\n')
		if len(line) > 0 {
			var req isolatedReq
			if jerr := json.Unmarshal(line, &req); jerr != nil {
				return jerr
			}
			resp := dispatchIsolated(b, req)
			rb, jerr := json.Marshal(resp)
			if jerr != nil {
				return jerr
			}
			if _, werr := out.Write(append(rb, '\n')); werr != nil {
				return werr
			}
		}
		if err != nil {
			if errors.Is(err, io.EOF) {
				return nil
			}
			return err
		}
	}
}

func dispatchIsolated(b *Bindings, req isolatedReq) isolatedResp {
	resp := isolatedResp{ID: req.ID}
	switch req.Op {
`)
	for _, e := range exports {
		fmt.Fprintf(buf, "\tcase %q:\n", e.exportSym)
		fmt.Fprintf(buf, "\t\tif len(req.Args) != %d {\n\t\t\tresp.Err = fmt.Sprintf(\"expected %d args, got %%d\", len(req.Args))\n\t\t\treturn resp\n\t\t}\n",
			len(e.params), len(e.params))
		var callArgs []string
		for i, p := range e.params {
			fmt.Fprintf(buf, "\t\tvar wa%d %s\n\t\tif err := json.Unmarshal(req.Args[%d], &wa%d); err != nil {\n\t\t\tresp.Err = err.Error()\n\t\t\treturn resp\n\t\t}\n",
				i, p.bt.wireType, i, i)
			fmt.Fprintf(buf, "\t\ta%d, err := %s\n\t\tif err != nil {\n\t\t\tresp.Err = err.Error()\n\t\t\treturn resp\n\t\t}\n",
				i, fromWireExpr(p.bt, fmt.Sprintf("wa%d", i), "0"))
			callArgs = append(callArgs, fmt.Sprintf("a%d", i))
		}
		if e.isUnitRet {
			op := ":="
			if len(e.params) > 0 {
				op = "="
			}
			fmt.Fprintf(buf, "\t\terr %s b.%s(%s)\n", op, e.goName, strings.Join(callArgs, ", "))
		} else {
			fmt.Fprintf(buf, "\t\tres, err := b.%s(%s)\n", e.goName, strings.Join(callArgs, ", "))
		}
		buf.WriteString("\t\tif err != nil {\n\t\t\tvar leanErr *lean.Error\n\t\t\tif errors.As(err, &leanErr) {\n\t\t\t\tresp.Kind = \"io\"\n\t\t\t\tresp.Err = leanErr.Message\n\t\t\t\treturn resp\n\t\t\t}\n")
		if e.res.mode == resExcept && e.res.errType.kind != kindString {
			et := *e.res.errType
			fmt.Fprintf(buf, "\t\t\tvar ee *ExceptError[%s]\n\t\t\tif errors.As(err, &ee) {\n\t\t\t\tresp.Kind = \"except_typed\"\n\t\t\t\tresp.Err = err.Error()\n", et.public)
			toWErr, canErr := toWireExpr(et, "ee.Value", "0")
			if canErr {
				fmt.Fprintf(buf, "\t\t\t\twv, werr := %s\n\t\t\t\tif werr != nil {\n\t\t\t\t\tresp.Err = werr.Error()\n\t\t\t\t\treturn resp\n\t\t\t\t}\n\t\t\t\tresp.ExceptVal, _ = json.Marshal(wv)\n", toWErr)
			} else {
				fmt.Fprintf(buf, "\t\t\t\tresp.ExceptVal, _ = json.Marshal(%s)\n", toWErr)
			}
			buf.WriteString("\t\t\t\treturn resp\n\t\t\t}\n")
		}
		buf.WriteString("\t\t\tresp.Kind = \"except\"\n\t\t\tresp.Err = err.Error()\n\t\t\treturn resp\n\t\t}\n")
		buf.WriteString("\t\tresp.OK = true\n")
		if !e.isUnitRet {
			toWRes, canErr := toWireExpr(e.res.val, "res", "0")
			if canErr {
				fmt.Fprintf(buf, "\t\twr, werr := %s\n\t\tif werr != nil {\n\t\t\tresp.OK = false\n\t\t\tresp.Err = werr.Error()\n\t\t\treturn resp\n\t\t}\n\t\tresp.Result, _ = json.Marshal(wr)\n", toWRes)
			} else {
				fmt.Fprintf(buf, "\t\tresp.Result, _ = json.Marshal(%s)\n", toWRes)
			}
		}
		buf.WriteString("\t\treturn resp\n")
	}
	buf.WriteString("\tdefault:\n\t\tresp.Err = fmt.Sprintf(\"unknown isolated operation %q\", req.Op)\n\t\treturn resp\n\t}\n}\n\n")
}

func toWireExpr(bt boundType, valExpr, depthExpr string) (string, bool) {
	switch bt.kind {
	case kindFloat:
		if bt.leanName == "Float" {
			return fmt.Sprintf("math.Float64bits(%s)", valExpr), false
		}
		return fmt.Sprintf("math.Float32bits(%s)", valExpr), false
	case kindNat, kindInt:
		return fmt.Sprintf("wireFromBigInt(%s)", valExpr), false
	case kindOption, kindArray, kindList, kindProd, kindSum, kindStruct:
		if bt.wireType == bt.public {
			return valExpr, false
		}
		return fmt.Sprintf("toWire_%s(%s, %s)", bt.codecKey, valExpr, depthExpr), true
	case kindInductive:
		return fmt.Sprintf("toWire_%s(%s, %s)", bt.codecKey, valExpr, depthExpr), true
	default:
		return valExpr, false
	}
}

func fromWireExpr(bt boundType, wireExpr, depthExpr string) string {
	switch bt.kind {
	case kindFloat:
		if bt.leanName == "Float" {
			return fmt.Sprintf("math.Float64frombits(%s), error(nil)", wireExpr)
		}
		return fmt.Sprintf("math.Float32frombits(%s), error(nil)", wireExpr)
	case kindNat, kindInt:
		return fmt.Sprintf("wireToBigInt(%s)", wireExpr)
	case kindOption, kindArray, kindList, kindProd, kindSum, kindStruct:
		if bt.wireType == bt.public {
			return fmt.Sprintf("%s, error(nil)", wireExpr)
		}
		return fmt.Sprintf("fromWire_%s(%s, %s)", bt.codecKey, wireExpr, depthExpr)
	case kindInductive:
		return fmt.Sprintf("fromWire_%s(%s, %s)", bt.codecKey, wireExpr, depthExpr)
	default:
		return fmt.Sprintf("%s, error(nil)", wireExpr)
	}
}

func writeWireHelpers(buf *bytes.Buffer, res *resolver) {
	if res.needBig {
		buf.WriteString(`
func wireFromBigInt(v *big.Int) *string {
	if v == nil {
		return nil
	}
	s := v.String()
	return &s
}

func wireToBigInt(s *string) (*big.Int, error) {
	if s == nil {
		return nil, nil
	}
	v, ok := new(big.Int).SetString(*s, 10)
	if !ok {
		return nil, fmt.Errorf("invalid big.Int %q", *s)
	}
	return v, nil
}
`)
	}

	for _, key := range res.wireOrder {
		bt := res.wireTypes[key]
		if bt.wireType == bt.public && bt.kind != kindInductive {
			continue
		}
		switch bt.kind {
		case kindOption:
			elem := *bt.elem
			toW, canErr := toWireExpr(elem, "*v", "depth+1")
			fmt.Fprintf(buf, "\nfunc toWire_%s(v %s, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn nil, fmt.Errorf(\"Lean Option exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tif v == nil {\n\t\treturn nil, nil\n\t}\n",
				bt.codecKey, bt.public, bt.wireType)
			if canErr {
				fmt.Fprintf(buf, "\tw, err := %s\n\tif err != nil {\n\t\treturn nil, err\n\t}\n\treturn &w, nil\n}\n", toW)
			} else {
				fmt.Fprintf(buf, "\tw := %s\n\treturn &w, nil\n}\n", toW)
			}
			fmt.Fprintf(buf, "\nfunc fromWire_%s(w %s, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn nil, fmt.Errorf(\"Lean Option exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tif w == nil {\n\t\treturn nil, nil\n\t}\n\tv, err := %s\n\tif err != nil {\n\t\treturn nil, err\n\t}\n\treturn &v, nil\n}\n",
				bt.codecKey, bt.wireType, bt.public, fromWireExpr(elem, "*w", "depth+1"))

		case kindArray, kindList:
			elem := *bt.elem
			toW, canErr := toWireExpr(elem, "x", "depth+1")
			fmt.Fprintf(buf, "\nfunc toWire_%s(v %s, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn nil, fmt.Errorf(\"Lean %s exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tif v == nil {\n\t\treturn nil, nil\n\t}\n\tout := make(%s, len(v))\n\tfor i, x := range v {\n",
				bt.codecKey, bt.public, bt.wireType, bt.leanName, bt.wireType)
			if canErr {
				fmt.Fprintf(buf, "\t\tw, err := %s\n\t\tif err != nil {\n\t\t\treturn nil, err\n\t\t}\n\t\tout[i] = w\n", toW)
			} else {
				fmt.Fprintf(buf, "\t\tout[i] = %s\n", toW)
			}
			fmt.Fprintf(buf, "\t}\n\treturn out, nil\n}\n")
			fmt.Fprintf(buf, "\nfunc fromWire_%s(w %s, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn nil, fmt.Errorf(\"Lean %s exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tif w == nil {\n\t\treturn nil, nil\n\t}\n\tout := make(%s, len(w))\n\tfor i, x := range w {\n\t\tv, err := %s\n\t\tif err != nil {\n\t\t\treturn nil, err\n\t\t}\n\t\tout[i] = v\n\t}\n\treturn out, nil\n}\n",
				bt.codecKey, bt.wireType, bt.public, bt.leanName, bt.public, fromWireExpr(elem, "x", "depth+1"))

		case kindProd:
			fst, snd := *bt.fst, *bt.snd
			toW0, err0 := toWireExpr(fst, "v.Fst", "depth+1")
			toW1, err1 := toWireExpr(snd, "v.Snd", "depth+1")
			fmt.Fprintf(buf, "\ntype %s struct {\n\tFst %s\n\tSnd %s\n}\n", bt.wireType, fst.wireType, snd.wireType)
			fmt.Fprintf(buf, "\nfunc toWire_%s(v %s, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn %s{}, fmt.Errorf(\"Lean Prod exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tvar out %s\n",
				bt.codecKey, bt.public, bt.wireType, bt.wireType, bt.wireType)
			if err0 || err1 {
				fmt.Fprintf(buf, "\tvar err error\n")
			}
			if err0 {
				fmt.Fprintf(buf, "\tif out.Fst, err = %s; err != nil {\n\t\treturn %s{}, err\n\t}\n", toW0, bt.wireType)
			} else {
				fmt.Fprintf(buf, "\tout.Fst = %s\n", toW0)
			}
			if err1 {
				fmt.Fprintf(buf, "\tif out.Snd, err = %s; err != nil {\n\t\treturn %s{}, err\n\t}\n", toW1, bt.wireType)
			} else {
				fmt.Fprintf(buf, "\tout.Snd = %s\n", toW1)
			}
			fmt.Fprintf(buf, "\treturn out, nil\n}\n")
			fmt.Fprintf(buf, "\nfunc fromWire_%s(w %s, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn %s{}, fmt.Errorf(\"Lean Prod exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tvar out %s\n\tvar err error\n\tif out.Fst, err = %s; err != nil {\n\t\treturn %s{}, err\n\t}\n\tif out.Snd, err = %s; err != nil {\n\t\treturn %s{}, err\n\t}\n\treturn out, nil\n}\n",
				bt.codecKey, bt.wireType, bt.public, bt.public, bt.public, fromWireExpr(fst, "w.Fst", "depth+1"), bt.public, fromWireExpr(snd, "w.Snd", "depth+1"), bt.public)

		case kindSum:
			fst, snd := *bt.fst, *bt.snd
			toW0, err0 := toWireExpr(fst, "v.Inl", "depth+1")
			toW1, err1 := toWireExpr(snd, "v.Inr", "depth+1")
			fmt.Fprintf(buf, "\ntype %s struct {\n\tIsRight bool\n\tInl %s\n\tInr %s\n}\n", bt.wireType, fst.wireType, snd.wireType)
			fmt.Fprintf(buf, "\nfunc toWire_%s(v %s, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn %s{}, fmt.Errorf(\"Lean Sum exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tout := %s{IsRight: v.IsRight}\n",
				bt.codecKey, bt.public, bt.wireType, bt.wireType, bt.wireType)
			if err0 || err1 {
				fmt.Fprintf(buf, "\tvar err error\n")
			}
			fmt.Fprintf(buf, "\tif !v.IsRight {\n")
			if err0 {
				fmt.Fprintf(buf, "\t\tout.Inl, err = %s\n", toW0)
			} else {
				fmt.Fprintf(buf, "\t\tout.Inl = %s\n", toW0)
			}
			buf.WriteString("\t} else {\n")
			if err1 {
				fmt.Fprintf(buf, "\t\tout.Inr, err = %s\n", toW1)
			} else {
				fmt.Fprintf(buf, "\t\tout.Inr = %s\n", toW1)
			}
			buf.WriteString("\t}\n")
			if err0 || err1 {
				fmt.Fprintf(buf, "\tif err != nil {\n\t\treturn %s{}, err\n\t}\n", bt.wireType)
			}
			fmt.Fprintf(buf, "\treturn out, nil\n}\n")
			fmt.Fprintf(buf, "\nfunc fromWire_%s(w %s, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn %s{}, fmt.Errorf(\"Lean Sum exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tout := %s{IsRight: w.IsRight}\n\tvar err error\n\tif !w.IsRight {\n\t\tout.Inl, err = %s\n\t} else {\n\t\tout.Inr, err = %s\n\t}\n\tif err != nil {\n\t\treturn %s{}, err\n\t}\n\treturn out, nil\n}\n",
				bt.codecKey, bt.wireType, bt.public, bt.public, bt.public, fromWireExpr(fst, "w.Inl", "depth+1"), fromWireExpr(snd, "w.Inr", "depth+1"), bt.public)

		case kindStruct:
			st := bt.st
			fmt.Fprintf(buf, "\ntype %s struct {\n", bt.wireType)
			for _, f := range st.fields {
				fmt.Fprintf(buf, "\t%s %s\n", f.goName, f.bt.wireType)
			}
			fmt.Fprintf(buf, "}\n\nfunc toWire_%s(v %s, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn %s{}, fmt.Errorf(\"Lean %s exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tvar out %s\n",
				st.codecKey, st.goName, bt.wireType, bt.wireType, st.goName, bt.wireType)
			hasErr := false
			for _, f := range st.fields {
				if _, canErr := toWireExpr(f.bt, "v."+f.goName, "depth+1"); canErr {
					hasErr = true
					break
				}
			}
			if hasErr {
				buf.WriteString("\tvar err error\n")
			}
			for _, f := range st.fields {
				toW, canErr := toWireExpr(f.bt, "v."+f.goName, "depth+1")
				if canErr {
					fmt.Fprintf(buf, "\tif out.%s, err = %s; err != nil {\n\t\treturn %s{}, err\n\t}\n", f.goName, toW, bt.wireType)
				} else {
					fmt.Fprintf(buf, "\tout.%s = %s\n", f.goName, toW)
				}
			}
			fmt.Fprintf(buf, "\treturn out, nil\n}\n\nfunc fromWire_%s(w %s, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn %s{}, fmt.Errorf(\"Lean %s exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tvar out %s\n\tvar err error\n",
				st.codecKey, bt.wireType, st.goName, st.goName, st.goName, st.goName)
			for _, f := range st.fields {
				fmt.Fprintf(buf, "\tif out.%s, err = %s; err != nil {\n\t\treturn %s{}, err\n\t}\n",
					f.goName, fromWireExpr(f.bt, "w."+f.goName, "depth+1"), st.goName)
			}
			fmt.Fprintf(buf, "\treturn out, nil\n}\n")

		case kindInductive:
			ind := bt.ind
			structName := "wire" + ind.goName
			fmt.Fprintf(buf, "\ntype %s struct {\n\tNil bool `json:\"nil,omitempty\"`\n\tTag uint32 `json:\"tag\"`\n\tData json.RawMessage `json:\"data,omitempty\"`\n}\n", structName)
			for _, c := range ind.ctors {
				if len(c.fields) == 0 {
					continue
				}
				fmt.Fprintf(buf, "\ntype wire%s struct {\n", c.goStruct)
				for _, f := range c.fields {
					fmt.Fprintf(buf, "\t%s %s\n", f.goName, f.bt.wireType)
				}
				buf.WriteString("}\n")
			}
			fmt.Fprintf(buf, "\nfunc toWire_%s(v %s, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn nil, fmt.Errorf(\"Lean %s exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tif v == nil {\n\t\treturn &%s{Nil: true}, nil\n\t}\n\tswitch x := v.(type) {\n",
				ind.codecKey, ind.goName, bt.wireType, ind.goName, structName)
			writeIndWireCases := func(deref string) {
				for _, c := range ind.ctors {
					prefix := ""
					if deref != "" {
						prefix = "*"
					}
					fmt.Fprintf(buf, "\tcase %s%s:\n", prefix, c.goStruct)
					if deref != "" {
						fmt.Fprintf(buf, "\t\tif x == nil {\n\t\t\treturn &%s{Nil: true}, nil\n\t\t}\n", structName)
					}
					if len(c.fields) == 0 {
						fmt.Fprintf(buf, "\t\treturn &%s{Tag: %d}, nil\n", structName, c.cidx)
					} else {
						fmt.Fprintf(buf, "\t\tvar wc wire%s\n", c.goStruct)
						for _, f := range c.fields {
							val := "x." + f.goName
							toW, canErr := toWireExpr(f.bt, val, "depth+1")
							if canErr {
								fmt.Fprintf(buf, "\t\t{\n\t\t\twf, err := %s\n\t\t\tif err != nil {\n\t\t\t\treturn nil, err\n\t\t\t}\n\t\t\twc.%s = wf\n\t\t}\n",
									toW, f.goName)
							} else {
								fmt.Fprintf(buf, "\t\twc.%s = %s\n", f.goName, toW)
							}
						}
						fmt.Fprintf(buf, "\t\tb, err := json.Marshal(wc)\n\t\tif err != nil {\n\t\t\treturn nil, err\n\t\t}\n\t\treturn &%s{Tag: %d, Data: b}, nil\n",
							structName, c.cidx)
					}
				}
			}
			writeIndWireCases("")
			writeIndWireCases("*")
			fmt.Fprintf(buf, "\tdefault:\n\t\treturn nil, fmt.Errorf(\"unexpected %s value %%T\", v)\n\t}\n}\n", ind.goName)

			fmt.Fprintf(buf, "\nfunc fromWire_%s(w %s, depth int) (%s, error) {\n\tif depth > maxCodecDepth {\n\t\treturn nil, fmt.Errorf(\"Lean %s exceeds max depth %%d\", maxCodecDepth)\n\t}\n\tif w == nil || w.Nil {\n\t\treturn nil, nil\n\t}\n\tswitch w.Tag {\n",
				ind.codecKey, bt.wireType, ind.goName, ind.goName)
			for _, c := range ind.ctors {
				fmt.Fprintf(buf, "\tcase %d:\n", c.cidx)
				if len(c.fields) == 0 {
					fmt.Fprintf(buf, "\t\treturn %s{}, nil\n", c.goStruct)
				} else {
					fmt.Fprintf(buf, "\t\tvar wc wire%s\n\t\tif err := json.Unmarshal(w.Data, &wc); err != nil {\n\t\t\treturn nil, err\n\t\t}\n\t\tvar out %s\n\t\tvar err error\n", c.goStruct, c.goStruct)
					for _, f := range c.fields {
						fmt.Fprintf(buf, "\t\tif out.%s, err = %s; err != nil {\n\t\t\treturn nil, err\n\t\t}\n",
							f.goName, fromWireExpr(f.bt, "wc."+f.goName, "depth+1"))
					}
					fmt.Fprintf(buf, "\t\treturn out, nil\n")
				}
			}
			fmt.Fprintf(buf, "\tdefault:\n\t\treturn nil, fmt.Errorf(\"unknown %s wire tag %%d\", w.Tag)\n\t}\n}\n", ind.goName)
		}
	}
}
