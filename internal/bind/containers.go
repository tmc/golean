package bind

import (
	"cmp"
	_ "embed"
	"fmt"
	"slices"
	"strings"

	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/liblean"
)

// The generated package can live outside the GoLean module. Keep these
// private helpers in that package so they need no public runtime API.
//
//go:embed array.go.txt
var arraySource string

//go:embed except.go.txt
var exceptSource string

//go:embed list.go.txt
var listSource string

//go:embed payload.go.txt
var payloadSource string

//go:embed verify.go.txt
var verifySource string

//go:embed isolated.go.txt
var isolatedSource string

type typeKind int

const (
	kindScalar typeKind = iota
	kindBool
	kindFloat
	kindString
	kindByteArray
	kindNat
	kindInt
	kindUnit
	kindOption
	kindArray
	kindList
	kindProd
	kindSum
	kindEnum
	kindStruct
	kindInductive
)

type resultMode int

const (
	resValue resultMode = iota
	resExcept
	resIO
)

type scalarSpec struct {
	public, raw, ir, zero string
	size                  int
	getter, setter        string
	signed                bool
	isFloat               bool
	isBool                bool
	maxBox                string
	boxExpr               func(expr string) string
	unboxFn               string
}

var scalarSpecs = map[string]scalarSpec{
	"UInt8": {
		public: "uint8", raw: "uint8", ir: "u8", zero: "0", size: 1,
		getter: "CtorGetUint8", setter: "CtorSetUint8",
		maxBox: "0xff", boxExpr: func(e string) string { return "lean.Box(uint64(" + e + "))" }, unboxFn: "readUInt8",
	},
	"UInt16": {
		public: "uint16", raw: "uint16", ir: "u16", zero: "0", size: 2,
		getter: "CtorGetUint16", setter: "CtorSetUint16",
		maxBox: "0xffff", boxExpr: func(e string) string { return "lean.Box(uint64(" + e + "))" }, unboxFn: "readUInt16",
	},
	"UInt32": {
		public: "uint32", raw: "uint32", ir: "u32", zero: "0", size: 4,
		getter: "CtorGetUint32", setter: "CtorSetUint32",
		maxBox: "0xffffffff", boxExpr: func(e string) string { return "lean.Box(uint64(" + e + "))" }, unboxFn: "readUInt32",
	},
	"UInt64": {
		public: "uint64", raw: "uint64", ir: "u64", zero: "0", size: 8,
		getter: "CtorGetUint64", setter: "CtorSetUint64",
		unboxFn: "readUInt64",
	},
	"Int8": {
		public: "int8", raw: "uint8", ir: "u8", zero: "0", size: 1, signed: true,
		getter: "CtorGetUint8", setter: "CtorSetUint8",
		maxBox: "0xff", boxExpr: func(e string) string { return "lean.BoxInt8(" + e + ")" }, unboxFn: "readInt8",
	},
	"Int16": {
		public: "int16", raw: "uint16", ir: "u16", zero: "0", size: 2, signed: true,
		getter: "CtorGetUint16", setter: "CtorSetUint16",
		maxBox: "0xffff", boxExpr: func(e string) string { return "lean.BoxInt16(" + e + ")" }, unboxFn: "readInt16",
	},
	"Int32": {
		public: "int32", raw: "uint32", ir: "u32", zero: "0", size: 4, signed: true,
		getter: "CtorGetUint32", setter: "CtorSetUint32",
		maxBox: "0xffffffff", boxExpr: func(e string) string { return "lean.BoxInt32(" + e + ")" }, unboxFn: "readInt32",
	},
	"Int64": {
		public: "int64", raw: "uint64", ir: "u64", zero: "0", size: 8, signed: true,
		getter: "CtorGetUint64", setter: "CtorSetUint64",
		unboxFn: "readInt64",
	},
	"Bool": {
		public: "bool", raw: "uint8", ir: "u8", zero: "false", size: 1, isBool: true,
		getter: "CtorGetUint8", setter: "CtorSetUint8",
		unboxFn: "readBool",
	},
	"Float": {
		public: "float64", raw: "float64", ir: "float", zero: "0", size: 8, isFloat: true,
		getter: "CtorGetFloat", setter: "CtorSetFloat",
		unboxFn: "readFloat",
	},
	"Float32": {
		public: "float32", raw: "float32", ir: "float32", zero: "0", size: 4, isFloat: true,
		getter: "CtorGetFloat32", setter: "CtorSetFloat32",
		unboxFn: "readFloat32",
	},
}

type boundType struct {
	kind     typeKind
	leanName string
	public   string
	raw      string
	zero     string
	wireType string
	spec     scalarSpec
	elem     *boundType
	fst      *boundType
	snd      *boundType
	st       *boundStruct
	en       *boundEnum
	ind      *boundInductive
	codecKey string
}

type resultSpec struct {
	mode    resultMode
	val     boundType
	errType *boundType
}

type boundField struct {
	leanName   string
	goName     string
	isObj      bool
	objIndex   uint32
	offset     uint32
	scalarSpec scalarSpec
	enumType   *boundEnum
	bt         boundType
}

type boundStruct struct {
	leanName string
	goName   string
	codecKey string
	numObjs  uint32
	ssize    uint32
	fields   []boundField
	needsWire bool
}

type boundEnumCtor struct {
	leanName string
	goConst  string
	cidx     uint16
}

type boundEnum struct {
	leanName string
	goName   string
	codecKey string
	ir       string // "u8" or "u16"
	raw      string // "uint8" or "uint16"
	ctors    []boundEnumCtor
}

type boundIndCtor struct {
	leanName string
	goStruct string
	cidx     uint32
	numObjs  uint32
	ssize    uint32
	fields   []boundField
}

type boundInductive struct {
	leanName  string
	goName    string
	codecKey  string
	method    string // is<GoName>
	ctors     []boundIndCtor
	needsWire bool
}

type boundPair struct {
	goName    string
	codecKey  string
	isSum     bool
	fst, snd  boundType
	needsWire bool
}

type resolver struct {
	arrays          bool
	lists           bool
	exceptions      bool
	typedExceptions bool
	payloads        bool
	needMath        bool
	needBig         bool

	typeDefs         map[string]compiler.TypeDef
	dupTypes         map[string]bool
	resolving        map[string]bool
	usedGoNames      map[string]string
	referencedTypes  map[string]compiler.TypeDef
	structsByLean    map[string]*boundStruct
	enumsByLean      map[string]*boundEnum
	inductivesByLean map[string]*boundInductive
	pairsByKey       map[string]*boundPair
	codecs           map[string]boundType
	codecOrder       []string
	wireTypes        map[string]boundType
	wireOrder        []string
}

var reservedGoNames = map[string]bool{
	"Bindings":                   true,
	"IsolatedBindings":           true,
	"IsolatedOption":             true,
	"Open":                       true,
	"OpenVerified":               true,
	"VerifyLibrary":              true,
	"OpenIsolated":               true,
	"ServeIsolated":              true,
	"ServeIsolatedIfRequested":   true,
	"WithWorkerBinary":           true,
	"WithWorkerCommand":          true,
	"SignatureManifest":          true,
	"ExportSignature":            true,
	"ParamSignature":             true,
	"TypeSignature":              true,
	"TypeLayout":                 true,
	"CtorLayout":                 true,
	"FieldLayout":                true,
	"ExceptError":                true,
	"ErrSignatureMismatch":       true,
	"ErrStaleLibrary":            true,
	"GeneratedABIDigest":         true,
	"GeneratedSignatureManifest": true,
}

func newResolver(types []compiler.TypeDef) *resolver {
	r := &resolver{
		typeDefs:         make(map[string]compiler.TypeDef, len(types)),
		dupTypes:         make(map[string]bool),
		resolving:        make(map[string]bool),
		usedGoNames:      make(map[string]string),
		referencedTypes:  make(map[string]compiler.TypeDef),
		structsByLean:    make(map[string]*boundStruct),
		enumsByLean:      make(map[string]*boundEnum),
		inductivesByLean: make(map[string]*boundInductive),
		pairsByKey:       make(map[string]*boundPair),
		codecs:           make(map[string]boundType),
		wireTypes:        make(map[string]boundType),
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

func (r *resolver) claimGoName(goName, owner string) error {
	if reservedGoNames[goName] {
		return fmt.Errorf("%s collides with reserved Go name %s", owner, goName)
	}
	if prev, ok := r.usedGoNames[goName]; ok && prev != owner {
		return fmt.Errorf("duplicate Go type name %s for %s and %s", goName, prev, owner)
	}
	r.usedGoNames[goName] = owner
	return nil
}

func simple(t compiler.LeanType, name string) bool {
	return t.Kind == "const" && t.Name == name && len(t.Args) == 0
}

func isRealWorldParam(t compiler.LeanType, ir string) bool {
	if ir != "void" || t.Kind != "const" {
		return false
	}
	if t.Name == "IO.RealWorld" && len(t.Args) == 0 {
		return true
	}
	if t.Name == "ST.Internal.Void" && len(t.Args) == 1 && simple(t.Args[0], "IO.RealWorld") {
		return true
	}
	return false
}

func isIOType(t compiler.LeanType) bool {
	return t.Kind == "const" && (t.Name == "EST.Out" || t.Name == "EStateM.Result") && len(t.Args) == 3 &&
		simple(t.Args[0], "IO.Error") && simple(t.Args[1], "IO.RealWorld")
}

func (r *resolver) result(t compiler.LeanType, ir string) (resultSpec, error) {
	if t.Kind == "const" && t.Name == "Except" {
		if ir != "object" || len(t.Args) != 2 {
			return resultSpec{}, fmt.Errorf("unsupported Lean type %s with IR %q: expected Except ε α with object IR", t, ir)
		}
		errT, err := r.resolve(t.Args[0], "", true)
		if err != nil {
			return resultSpec{}, fmt.Errorf("Except error type %s: %w", t.Args[0], err)
		}
		okT, err := r.resolve(t.Args[1], "", true)
		if err != nil {
			return resultSpec{}, fmt.Errorf("Except success type %s: %w", t.Args[1], err)
		}
		r.payloads = true
		r.exceptions = true
		if errT.kind != kindString {
			r.typedExceptions = true
		}
		r.registerWire(errT)
		r.registerWire(okT)
		return resultSpec{mode: resExcept, val: okT, errType: &errT}, nil
	}
	if isIOType(t) {
		if ir != "object" {
			return resultSpec{}, fmt.Errorf("unsupported Lean IO type %s with IR %q", t, ir)
		}
		okT, err := r.resolve(t.Args[2], "", true)
		if err != nil {
			return resultSpec{}, fmt.Errorf("IO result type %s: %w", t.Args[2], err)
		}
		r.payloads = true
		r.registerWire(okT)
		return resultSpec{mode: resIO, val: okT}, nil
	}
	bt, err := r.resolve(t, ir, false)
	if err != nil {
		return resultSpec{}, err
	}
	r.registerWire(bt)
	return resultSpec{mode: resValue, val: bt}, nil
}

func (r *resolver) resolve(ty compiler.LeanType, ir string, inSlot bool) (boundType, error) {
	if ty.Kind != "const" {
		return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
	}
	switch ty.Name {
	case "Except":
		return boundType{}, fmt.Errorf("Except is supported only as a result")
	case "EST.Out", "EStateM.Result", "IO.Error", "IO.RealWorld", "ST.Internal.Void":
		return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
	case "Unit", "PUnit":
		if !inSlot || len(ty.Args) != 0 {
			return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
		}
		r.payloads = true
		return boundType{
			kind: kindUnit, leanName: ty.Name, public: "struct{}", raw: "lean.Object",
			zero: "struct{}{}", wireType: "struct{}", codecKey: "Unit",
		}, nil
	case "Option":
		if len(ty.Args) != 1 {
			return boundType{}, fmt.Errorf("unsupported Lean type %s: Option requires 1 type argument", ty)
		}
		if !inSlot && ir != "tobject" {
			return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
		}
		elem, err := r.resolve(ty.Args[0], "", true)
		if err != nil {
			return boundType{}, err
		}
		r.payloads = true
		bt := boundType{
			kind: kindOption, leanName: "Option",
			public: "*" + elem.public, raw: "lean.Object", zero: "nil",
			wireType: "*" + elem.wireType,
			elem:     &elem, codecKey: "Opt_" + elem.codecKey,
		}
		r.registerCodec(bt)
		r.registerWire(bt)
		return bt, nil
	case "Array":
		if len(ty.Args) != 1 {
			return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q: expected Array α with object IR", ty, ir)
		}
		if !inSlot && ir != "object" {
			return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q: expected Array with object IR", ty, ir)
		}
		elem, err := r.resolve(ty.Args[0], "", true)
		if err != nil {
			return boundType{}, err
		}
		r.payloads = true
		r.arrays = true
		bt := boundType{
			kind: kindArray, leanName: "Array",
			public: "[]" + elem.public, raw: "lean.Object", zero: "nil",
			wireType: "[]" + elem.wireType,
			elem:     &elem, codecKey: "Arr_" + elem.codecKey,
		}
		r.registerCodec(bt)
		r.registerWire(bt)
		return bt, nil
	case "List":
		if len(ty.Args) != 1 {
			return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
		}
		if !inSlot && ir != "tobject" && ir != "object" {
			return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q: expected List with tobject or object IR", ty, ir)
		}
		elem, err := r.resolve(ty.Args[0], "", true)
		if err != nil {
			return boundType{}, err
		}
		r.payloads = true
		r.lists = true
		bt := boundType{
			kind: kindList, leanName: "List",
			public: "[]" + elem.public, raw: "lean.Object", zero: "nil",
			wireType: "[]" + elem.wireType,
			elem:     &elem, codecKey: "List_" + elem.codecKey,
		}
		r.registerCodec(bt)
		r.registerWire(bt)
		return bt, nil
	case "Prod", "Sum":
		if len(ty.Args) != 2 {
			return boundType{}, fmt.Errorf("unsupported Lean type %s: requires 2 type arguments", ty)
		}
		if !inSlot && ir != "object" {
			return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
		}
		fst, err := r.resolve(ty.Args[0], "", true)
		if err != nil {
			return boundType{}, err
		}
		snd, err := r.resolve(ty.Args[1], "", true)
		if err != nil {
			return boundType{}, err
		}
		isSum := ty.Name == "Sum"
		goName := fmt.Sprintf("%s_%s_%s", ty.Name, fst.codecKey, snd.codecKey)
		if err := r.claimGoName(goName, ty.String()); err != nil {
			return boundType{}, err
		}
		needsWire := fst.wireType != fst.public || snd.wireType != snd.public
		wireName := goName
		if needsWire {
			wireName = "wire" + goName
		}
		r.pairsByKey[goName] = &boundPair{
			goName: goName, codecKey: goName, isSum: isSum, fst: fst, snd: snd, needsWire: needsWire,
		}
		kind := kindProd
		if isSum {
			kind = kindSum
		}
		r.payloads = true
		bt := boundType{
			kind: kind, leanName: ty.Name,
			public: goName, raw: "lean.Object", zero: goName + "{}",
			wireType: wireName,
			fst:      &fst, snd: &snd, codecKey: goName,
		}
		r.registerCodec(bt)
		r.registerWire(bt)
		return bt, nil
	}

	if len(ty.Args) != 0 {
		return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
	}
	if s, ok := scalarSpecs[ty.Name]; ok {
		if !inSlot && s.ir != ir {
			return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
		}
		k := kindScalar
		if s.isBool {
			k = kindBool
		} else if s.isFloat {
			k = kindFloat
			r.needMath = true
		}
		if inSlot {
			r.payloads = true
		}
		wireType := s.public
		if ty.Name == "Float" {
			wireType = "uint64"
		} else if ty.Name == "Float32" {
			wireType = "uint32"
		}
		bt := boundType{
			kind: k, leanName: ty.Name, public: s.public, raw: s.raw, zero: s.zero,
			wireType: wireType, spec: s, codecKey: ty.Name,
		}
		r.registerWire(bt)
		return bt, nil
	}
	switch ty.Name {
	case "String":
		if !inSlot && ir != "object" {
			return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
		}
		r.payloads = true
		return boundType{
			kind: kindString, leanName: "String", public: "string", raw: "lean.Object",
			zero: `""`, wireType: "string", codecKey: "String",
		}, nil
	case "ByteArray":
		if !inSlot && ir != "object" {
			return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
		}
		return boundType{
			kind: kindByteArray, leanName: "ByteArray", public: "[]byte", raw: "lean.Object",
			zero: "nil", wireType: "[]byte", codecKey: "ByteArray",
		}, nil
	case "Nat":
		if !inSlot && ir != "tobject" && ir != "object" {
			return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
		}
		r.needBig = true
		bt := boundType{
			kind: kindNat, leanName: "Nat", public: "*big.Int", raw: "lean.Object",
			zero: "nil", wireType: "*string", codecKey: "Nat",
		}
		r.registerWire(bt)
		return bt, nil
	case "Int":
		if !inSlot && ir != "tobject" && ir != "object" {
			return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
		}
		r.needBig = true
		bt := boundType{
			kind: kindInt, leanName: "Int", public: "*big.Int", raw: "lean.Object",
			zero: "nil", wireType: "*string", codecKey: "Int",
		}
		r.registerWire(bt)
		return bt, nil
	}

	if r.dupTypes[ty.Name] {
		return boundType{}, fmt.Errorf("duplicate type definition %s", ty.Name)
	}
	td, ok := r.typeDefs[ty.Name]
	if !ok {
		return boundType{}, fmt.Errorf("unsupported Lean type %s with IR %q", ty, ir)
	}
	r.referencedTypes[td.Name] = td

	if td.Structure {
		if !inSlot && ir != "object" {
			return boundType{}, fmt.Errorf("unsupported structure %s with IR %q", td.Name, ir)
		}
		st, err := r.resolveStruct(td)
		if err != nil {
			return boundType{}, err
		}
		r.payloads = true
		wireType := st.goName
		if st.needsWire {
			wireType = "wire" + st.goName
		}
		bt := boundType{
			kind: kindStruct, leanName: td.Name, public: st.goName, raw: "lean.Object",
			zero: st.goName + "{}", wireType: wireType, st: st, codecKey: st.codecKey,
		}
		r.registerCodec(bt)
		r.registerWire(bt)
		return bt, nil
	}

	if td.IR == "u8" || td.IR == "u16" {
		en, err := r.resolveEnum(td, ir, inSlot)
		if err != nil {
			return boundType{}, err
		}
		r.payloads = true
		bt := boundType{
			kind: kindEnum, leanName: td.Name, public: en.goName, raw: en.raw,
			zero: en.goName + "(0)", wireType: en.goName, en: en, codecKey: en.codecKey,
		}
		r.registerCodec(bt)
		r.registerWire(bt)
		return bt, nil
	}

	if !inSlot && ir != "object" && ir != "tobject" {
		return boundType{}, fmt.Errorf("unsupported inductive %s with IR %q", td.Name, ir)
	}
	ind, err := r.resolveInductive(td)
	if err != nil {
		return boundType{}, err
	}
	r.payloads = true
	wireType := "*wire" + ind.goName
	bt := boundType{
		kind: kindInductive, leanName: td.Name, public: ind.goName, raw: "lean.Object",
		zero: "nil", wireType: wireType, ind: ind, codecKey: ind.codecKey,
	}
	r.registerCodec(bt)
	r.registerWire(bt)
	return bt, nil
}

func (r *resolver) registerCodec(bt boundType) {
	if _, ok := r.codecs[bt.codecKey]; !ok {
		r.codecs[bt.codecKey] = bt
		r.codecOrder = append(r.codecOrder, bt.codecKey)
	}
}

func (r *resolver) registerWire(bt boundType) {
	if _, ok := r.wireTypes[bt.codecKey]; !ok {
		r.wireTypes[bt.codecKey] = bt
		r.wireOrder = append(r.wireOrder, bt.codecKey)
	}
}

func (r *resolver) checkTypeHeader(td compiler.TypeDef, kindLabel string) (string, error) {
	if td.Params != 0 {
		return "", fmt.Errorf("unsupported %s %s: parameterized", kindLabel, td.Name)
	}
	if td.Indices != 0 {
		return "", fmt.Errorf("unsupported %s %s: indexed", kindLabel, td.Name)
	}
	if td.Trivial != nil {
		return "", fmt.Errorf("unsupported %s %s: trivial single-field representation", kindLabel, td.Name)
	}
	short := td.Name[strings.LastIndexByte(td.Name, '.')+1:]
	if !ident.MatchString(short) {
		return "", fmt.Errorf("invalid %s name %q", kindLabel, td.Name)
	}
	goName := strings.ToUpper(short[:1]) + short[1:]
	if err := r.claimGoName(goName, td.Name); err != nil {
		return "", fmt.Errorf("%s %s: %w", kindLabel, td.Name, err)
	}
	return goName, nil
}

func (r *resolver) resolveFields(typeLabel, typeName string, ctor compiler.CtorDef, strictFieldNames bool) ([]boundField, error) {
	maxObjs := liblean.Unbox(liblean.GetMaxCtorNumObjs(0))
	maxScalars := liblean.Unbox(liblean.GetMaxCtorScalarsSize(0))
	if ctor.Ctor.USize != 0 {
		return nil, fmt.Errorf("unsupported %s %s: has %d usize fields", typeLabel, typeName, ctor.Ctor.USize)
	}
	if ctor.Ctor.Size < 0 || uint64(ctor.Ctor.Size) > maxObjs {
		return nil, fmt.Errorf("unsupported %s %s: object field count %d exceeds maximum %d", typeLabel, typeName, ctor.Ctor.Size, maxObjs)
	}
	if ctor.Ctor.SSize < 0 || uint64(ctor.Ctor.SSize) > maxScalars {
		return nil, fmt.Errorf("unsupported %s %s: scalar size %d exceeds maximum %d", typeLabel, typeName, ctor.Ctor.SSize, maxScalars)
	}
	if ctor.Arity != 0 && ctor.Arity != len(ctor.Fields) {
		return nil, fmt.Errorf("unsupported %s %s: arity %d does not match %d fields", typeLabel, typeName, ctor.Arity, len(ctor.Fields))
	}

	type byteRange struct{ start, end int }
	var ranges []byteRange
	objSlots := make(map[int]bool, ctor.Ctor.Size)
	seenFields := make(map[string]bool, len(ctor.Fields))
	fields := make([]boundField, 0, len(ctor.Fields))

	for idx, f := range ctor.Fields {
		var goField string
		if ident.MatchString(f.Name) {
			cand := strings.ToUpper(f.Name[:1]) + f.Name[1:]
			if seenFields[cand] {
				if strictFieldNames {
					return nil, fmt.Errorf("%s %s: duplicate Go field name %s", typeLabel, typeName, cand)
				}
				goField = fmt.Sprintf("Field%d", idx)
			} else {
				goField = cand
			}
		} else {
			if strictFieldNames {
				return nil, fmt.Errorf("unsupported %s %s: invalid field name %q", typeLabel, typeName, f.Name)
			}
			goField = fmt.Sprintf("Field%d", idx)
		}
		for seenFields[goField] {
			goField += "_"
		}
		seenFields[goField] = true

		switch f.Layout.Kind {
		case "object":
			if f.Layout.Index < 0 || f.Layout.Index >= ctor.Ctor.Size {
				return nil, fmt.Errorf("unsupported %s %s field %s: object index %d out of bounds [0, %d)", typeLabel, typeName, f.Name, f.Layout.Index, ctor.Ctor.Size)
			}
			if objSlots[f.Layout.Index] {
				return nil, fmt.Errorf("unsupported %s %s field %s: duplicate object index %d", typeLabel, typeName, f.Name, f.Layout.Index)
			}
			objSlots[f.Layout.Index] = true
			if f.Type.Kind == "const" && len(f.Type.Args) == 0 {
				if _, isScalar := scalarSpecs[f.Type.Name]; isScalar {
					return nil, fmt.Errorf("unsupported %s %s field %s: scalar type %s with object layout", typeLabel, typeName, f.Name, f.Type)
				}
			}
			bt, err := r.resolve(f.Type, "", true)
			if err != nil {
				return nil, fmt.Errorf("unsupported %s %s field %s: %w", typeLabel, typeName, f.Name, err)
			}
			fields = append(fields, boundField{
				leanName: f.Name, goName: goField, isObj: true, objIndex: uint32(f.Layout.Index), bt: bt,
			})
		case "scalar":
			if f.Type.Kind != "const" || len(f.Type.Args) != 0 {
				return nil, fmt.Errorf("unsupported %s %s field %s: unsupported type %s", typeLabel, typeName, f.Name, f.Type)
			}
			if spec, ok := scalarSpecs[f.Type.Name]; ok {
				if f.Layout.Type != spec.ir || f.Layout.Size != spec.size {
					return nil, fmt.Errorf("unsupported %s %s field %s: layout (%s, %d) does not match %s", typeLabel, typeName, f.Name, f.Layout.Type, f.Layout.Size, f.Type.Name)
				}
				if f.Layout.Offset < 0 || f.Layout.Offset > ctor.Ctor.SSize-f.Layout.Size {
					return nil, fmt.Errorf("unsupported %s %s field %s: offset %d..%d out of bounds for scalar size %d", typeLabel, typeName, f.Name, f.Layout.Offset, f.Layout.Offset+f.Layout.Size, ctor.Ctor.SSize)
				}
				if spec.isFloat {
					r.needMath = true
				}
				ranges = append(ranges, byteRange{start: f.Layout.Offset, end: f.Layout.Offset + f.Layout.Size})
				fields = append(fields, boundField{
					leanName: f.Name, goName: goField, offset: uint32(ctor.Ctor.Size)*8 + uint32(f.Layout.Offset), scalarSpec: spec,
					bt: boundType{
						kind: func() typeKind {
							if spec.isBool {
								return kindBool
							}
							if spec.isFloat {
								return kindFloat
							}
							return kindScalar
						}(),
						leanName: f.Type.Name, public: spec.public, raw: spec.raw, zero: spec.zero,
						wireType: func() string {
							if f.Type.Name == "Float" {
								return "uint64"
							}
							if f.Type.Name == "Float32" {
								return "uint32"
							}
							return spec.public
						}(),
						spec: spec, codecKey: f.Type.Name,
					},
				})
				continue
			}
			// Check pure enum scalar field.
			bt, err := r.resolve(f.Type, f.Layout.Type, false)
			if err != nil || bt.kind != kindEnum {
				return nil, fmt.Errorf("unsupported %s %s field %s: unsupported type %s", typeLabel, typeName, f.Name, f.Type)
			}
			wantSize := 1
			if bt.en.ir == "u16" {
				wantSize = 2
			}
			if f.Layout.Type != bt.en.ir || f.Layout.Size != wantSize {
				return nil, fmt.Errorf("unsupported %s %s field %s: layout (%s, %d) does not match %s", typeLabel, typeName, f.Name, f.Layout.Type, f.Layout.Size, f.Type.Name)
			}
			if f.Layout.Offset < 0 || f.Layout.Offset > ctor.Ctor.SSize-f.Layout.Size {
				return nil, fmt.Errorf("unsupported %s %s field %s: offset %d..%d out of bounds for scalar size %d", typeLabel, typeName, f.Name, f.Layout.Offset, f.Layout.Offset+f.Layout.Size, ctor.Ctor.SSize)
			}
			getter, setter := "CtorGetUint8", "CtorSetUint8"
			if wantSize == 2 {
				getter, setter = "CtorGetUint16", "CtorSetUint16"
			}
			ranges = append(ranges, byteRange{start: f.Layout.Offset, end: f.Layout.Offset + f.Layout.Size})
			fields = append(fields, boundField{
				leanName: f.Name, goName: goField, offset: uint32(ctor.Ctor.Size)*8 + uint32(f.Layout.Offset),
				scalarSpec: scalarSpec{public: bt.public, raw: bt.raw, ir: bt.en.ir, size: wantSize, getter: getter, setter: setter},
				enumType:   bt.en, bt: bt,
			})
		default:
			return nil, fmt.Errorf("unsupported %s %s field %s: layout %q is not object or scalar", typeLabel, typeName, f.Name, f.Layout.Kind)
		}
	}

	if len(objSlots) != ctor.Ctor.Size {
		return nil, fmt.Errorf("unsupported %s %s: constructor declares %d object slots but %d fields use object layout", typeLabel, typeName, ctor.Ctor.Size, len(objSlots))
	}
	slices.SortFunc(ranges, func(a, b byteRange) int {
		if c := cmp.Compare(a.start, b.start); c != 0 {
			return c
		}
		return cmp.Compare(a.end, b.end)
	})
	for i := 1; i < len(ranges); i++ {
		if ranges[i].start < ranges[i-1].end {
			return nil, fmt.Errorf("unsupported %s %s: overlapping scalar fields", typeLabel, typeName)
		}
	}
	for _, f := range ctor.Fields {
		if f.Layout.Kind == "scalar" && f.Layout.Offset%f.Layout.Size != 0 {
			return nil, fmt.Errorf("unsupported %s %s field %s: offset %d is not %d-byte aligned", typeLabel, typeName, f.Name, f.Layout.Offset, f.Layout.Size)
		}
	}
	return fields, nil
}

func (r *resolver) resolveStruct(td compiler.TypeDef) (*boundStruct, error) {
	if st, ok := r.structsByLean[td.Name]; ok {
		return st, nil
	}
	if r.resolving[td.Name] {
		return nil, fmt.Errorf("unsupported structure %s: recursive", td.Name)
	}
	if td.Recursive {
		return nil, fmt.Errorf("unsupported structure %s: recursive", td.Name)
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
	if ctor.Ctor.Size == 0 && ctor.Ctor.SSize <= 0 {
		return nil, fmt.Errorf("unsupported structure %s: empty scalar payload", td.Name)
	}
	if len(ctor.Fields) == 0 {
		return nil, fmt.Errorf("unsupported structure %s: no fields", td.Name)
	}
	goName, err := r.checkTypeHeader(td, "structure")
	if err != nil {
		return nil, err
	}
	r.resolving[td.Name] = true
	defer delete(r.resolving, td.Name)

	fields, err := r.resolveFields("structure", td.Name, ctor, true)
	if err != nil {
		return nil, err
	}
	needsWire := false
	for _, f := range fields {
		if f.bt.wireType != f.bt.public {
			needsWire = true
			break
		}
	}
	st := &boundStruct{
		leanName:  td.Name,
		goName:    goName,
		codecKey:  goName,
		numObjs:   uint32(ctor.Ctor.Size),
		ssize:     uint32(ctor.Ctor.SSize),
		fields:    fields,
		needsWire: needsWire,
	}
	r.structsByLean[td.Name] = st
	return st, nil
}

func (r *resolver) resolveEnum(td compiler.TypeDef, ir string, inSlot bool) (*boundEnum, error) {
	if en, ok := r.enumsByLean[td.Name]; ok {
		if !inSlot && ir != en.ir {
			return nil, fmt.Errorf("unsupported enum %s with IR %q", td.Name, ir)
		}
		return en, nil
	}
	if td.Recursive {
		return nil, fmt.Errorf("unsupported enum %s: recursive", td.Name)
	}
	if !inSlot && ir != td.IR {
		return nil, fmt.Errorf("unsupported enum %s with IR %q", td.Name, ir)
	}
	if len(td.Ctors) == 0 {
		return nil, fmt.Errorf("unsupported enum %s: no constructors", td.Name)
	}
	goName, err := r.checkTypeHeader(td, "enum")
	if err != nil {
		return nil, err
	}
	raw := "uint8"
	maxCidx := 0xff
	if td.IR == "u16" {
		raw = "uint16"
		maxCidx = 0xffff
	}
	seenCidx := make(map[int]bool, len(td.Ctors))
	ctors := make([]boundEnumCtor, 0, len(td.Ctors))
	for _, c := range td.Ctors {
		if c.Arity != 0 || len(c.Fields) != 0 || c.Ctor.Size != 0 || c.Ctor.USize != 0 || c.Ctor.SSize != 0 {
			return nil, fmt.Errorf("unsupported enum %s constructor %s: non-nullary", td.Name, c.Name)
		}
		if c.Ctor.Cidx < 0 || c.Ctor.Cidx > maxCidx || seenCidx[c.Ctor.Cidx] {
			return nil, fmt.Errorf("unsupported enum %s constructor %s: invalid cidx %d", td.Name, c.Name, c.Ctor.Cidx)
		}
		seenCidx[c.Ctor.Cidx] = true
		cShort := c.Name[strings.LastIndexByte(c.Name, '.')+1:]
		if !ident.MatchString(cShort) {
			return nil, fmt.Errorf("invalid enum constructor name %q", c.Name)
		}
		constName := goName + strings.ToUpper(cShort[:1]) + cShort[1:]
		if err := r.claimGoName(constName, c.Name); err != nil {
			return nil, err
		}
		ctors = append(ctors, boundEnumCtor{
			leanName: c.Name,
			goConst:  constName,
			cidx:     uint16(c.Ctor.Cidx),
		})
	}
	en := &boundEnum{
		leanName: td.Name,
		goName:   goName,
		codecKey: goName,
		ir:       td.IR,
		raw:      raw,
		ctors:    ctors,
	}
	r.enumsByLean[td.Name] = en
	return en, nil
}

func (r *resolver) resolveInductive(td compiler.TypeDef) (*boundInductive, error) {
	if ind, ok := r.inductivesByLean[td.Name]; ok {
		return ind, nil
	}
	if td.IR != "object" && td.IR != "tobject" {
		return nil, fmt.Errorf("unsupported inductive %s with IR %q", td.Name, td.IR)
	}
	if len(td.Ctors) == 0 {
		return nil, fmt.Errorf("unsupported inductive %s: no constructors", td.Name)
	}
	goName, err := r.checkTypeHeader(td, "inductive")
	if err != nil {
		return nil, err
	}
	ind := &boundInductive{
		leanName:  td.Name,
		goName:    goName,
		codecKey:  goName,
		method:    "is" + goName,
		needsWire: true,
	}
	// Register before recursing into constructor fields to allow recursion.
	r.inductivesByLean[td.Name] = ind

	seenCidx := make(map[int]bool, len(td.Ctors))
	maxTag := int(liblean.Unbox(liblean.GetMaxCtorTag(0)))
	for _, c := range td.Ctors {
		if c.Ctor.Cidx < 0 || c.Ctor.Cidx > maxTag || seenCidx[c.Ctor.Cidx] {
			delete(r.inductivesByLean, td.Name)
			return nil, fmt.Errorf("unsupported inductive %s constructor %s: invalid cidx %d", td.Name, c.Name, c.Ctor.Cidx)
		}
		seenCidx[c.Ctor.Cidx] = true
		cShort := c.Name[strings.LastIndexByte(c.Name, '.')+1:]
		if !ident.MatchString(cShort) {
			delete(r.inductivesByLean, td.Name)
			return nil, fmt.Errorf("invalid inductive constructor name %q", c.Name)
		}
		goStruct := goName + strings.ToUpper(cShort[:1]) + cShort[1:]
		if err := r.claimGoName(goStruct, c.Name); err != nil {
			delete(r.inductivesByLean, td.Name)
			return nil, err
		}
		fields, err := r.resolveFields("inductive", td.Name+"."+cShort, c, false)
		if err != nil {
			delete(r.inductivesByLean, td.Name)
			return nil, err
		}
		ind.ctors = append(ind.ctors, boundIndCtor{
			leanName: c.Name,
			goStruct: goStruct,
			cidx:     uint32(c.Ctor.Cidx),
			numObjs:  uint32(c.Ctor.Size),
			ssize:    uint32(c.Ctor.SSize),
			fields:   fields,
		})
	}
	return ind, nil
}

func (r *resolver) helpers() string {
	var src string
	if r.payloads {
		src += payloadSource
	}
	if r.arrays {
		src += arraySource
	}
	if r.lists {
		src += listSource
	}
	if r.exceptions {
		src += exceptSource
	}
	return src
}
