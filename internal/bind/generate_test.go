package bind

import (
	"encoding/json"
	"fmt"
	"go/parser"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/liblean"
	"github.com/tmc/golean/toolchain"
)

func testRecord(t *testing.T, raw string) *compiler.Record {
	t.Helper()
	return &compiler.Record{
		Schema:  1,
		Root:    "M",
		Profile: toolchain.Profile{Release: liblean.HeaderRelease, Revision: liblean.HeaderCommit},
		Raw:     json.RawMessage(raw),
	}
}

func TestGenerate(t *testing.T) {
	const desc = `{"root":"M","modules":["M"],"types":[],"policy":[],"axioms":[],"missing":[],"theorems":[],
	"decls":[{"name":"M.f","params":[{"ty":"u8"}],"type":"u16"}],
	"exports":[{"decl":"M.f","module":"M","export":"m_f","params":[{"type":{"kind":"const","name":"Bool"}}],"ret":{"kind":"const","name":"UInt16"}}]}`
	for _, test := range []struct{ name, from, to, want string }{
		{"bool", "", "", ""},
		{"argument", "u8", "u32", "parameter 1"},
		{"result", "u16", "object", "result"},
		{"unsupported", "UInt16", "Nat", "unsupported"},
		{"arity", `{"ty":"u8"}`, "", "arity"},
		{"invalid", "m_f", "m-f", "invalid export"},
		{"extern", `"type":"u16"`, `"type":"u16","extern":true`, "missing code"},
		{"constant", "", "", "nullary export"},
		{"revision", "", "", "bindings require"},
		{"duplicate", "", "", "duplicate Go name"},
	} {
		t.Run(test.name, func(t *testing.T) {
			r := &compiler.Record{Schema: 1, Root: "M", Profile: toolchain.Profile{Release: liblean.HeaderRelease, Revision: liblean.HeaderCommit}, Raw: json.RawMessage(strings.Replace(desc, test.from, test.to, 1))}
			switch test.name {
			case "revision":
				r.Profile.Revision = "wrong"
			case "duplicate", "constant":
				d, err := r.Decode()
				if err != nil {
					t.Fatal(err)
				}
				if test.name == "constant" {
					d.Decls[0].Params = nil
					d.Exports[0].Params = nil
				} else {
					d.Exports = append(d.Exports, d.Exports[0])
				}
				r.Raw, err = json.Marshal(d)
				if err != nil {
					t.Fatal(err)
				}
			}
			got, err := Generate("example", r)
			if test.want == "" {
				if err != nil || !strings.Contains(string(got), "without a Go error") || !strings.Contains(string(got), "Direct calls cannot be interrupted") || !strings.Contains(string(got), "F func(a0 bool) (uint16, error)") {
					t.Fatal(string(got), err)
				}
			} else if err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("got %v, want %q", err, test.want)
			}
		})
	}
}

func TestGenerateRichTypes(t *testing.T) {
	const desc = `{
	"root":"M","modules":["M"],"policy":[],"axioms":[],"missing":[],"theorems":[],
	"types":[
		{
			"name":"M.UnusedBroken",
			"ir":"u8","structure":false,"params":0,"indices":0,"recursive":false,"trivial":null,
			"ctors":[{"name":"M.UnusedBroken.a","ctor":{"name":"M.UnusedBroken.a","cidx":0,"size":0,"usize":0,"ssize":0},"arity":0,"fields":[]},
			         {"name":"M.UnusedBroken.b","ctor":{"name":"M.UnusedBroken.b","cidx":1,"size":0,"usize":0,"ssize":0},"arity":0,"fields":[]}]
		},
		{
			"name":"M.Pair64",
			"ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
			"ctors":[{
				"name":"M.Pair64.mk",
				"ctor":{"name":"M.Pair64.mk","cidx":0,"size":0,"usize":0,"ssize":16},
				"arity":2,
				"fields":[
					{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]},
					{"name":"b","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,8,"u64"]}
				]
			}]
		},
		{
			"name":"M.MixedRev",
			"ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
			"ctors":[{
				"name":"M.MixedRev.mk",
				"ctor":{"name":"M.MixedRev.mk","cidx":0,"size":0,"usize":0,"ssize":16},
				"arity":5,
				"fields":[
					{"name":"d","type":{"kind":"const","name":"Bool","args":[]},"layout":["scalar",1,14,"u8"]},
					{"name":"c","type":{"kind":"const","name":"UInt8","args":[]},"layout":["scalar",1,15,"u8"]},
					{"name":"e","type":{"kind":"const","name":"UInt16","args":[]},"layout":["scalar",2,12,"u16"]},
					{"name":"b","type":{"kind":"const","name":"UInt32","args":[]},"layout":["scalar",4,8,"u32"]},
					{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]}
				]
			}]
		}
	],
	"decls":[
		{"name":"M.bytesEcho","params":[{"ty":"object"},{"ty":"object"}],"type":"object"},
		{"name":"M.optRound","params":[{"ty":"object"},{"ty":"tobject"},{"ty":"object"}],"type":"tobject"},
		{"name":"M.pairSwap","params":[{"ty":"object"}],"type":"object"},
		{"name":"M.mixedEcho","params":[{"ty":"object"},{"ty":"object"}],"type":"object"}
	],
	"exports":[
		{
			"decl":"M.bytesEcho","module":"M","export":"m_bytes_echo",
			"params":[
				{"name":"prefix","type":{"kind":"const","name":"String","args":[]}},
				{"name":"data","type":{"kind":"const","name":"ByteArray","args":[]}}
			],
			"ret":{"kind":"const","name":"ByteArray","args":[]}
		},
		{
			"decl":"M.optRound","module":"M","export":"m_opt_round",
			"params":[
				{"name":"tag","type":{"kind":"const","name":"String","args":[]}},
				{"name":"opt","type":{"kind":"const","name":"Option","args":[{"kind":"const","name":"UInt64","args":[]}]}},
				{"name":"buf","type":{"kind":"const","name":"ByteArray","args":[]}}
			],
			"ret":{"kind":"const","name":"Option","args":[{"kind":"const","name":"UInt64","args":[]}]}
		},
		{
			"decl":"M.pairSwap","module":"M","export":"m_pair_swap",
			"params":[{"name":"p","type":{"kind":"const","name":"M.Pair64","args":[]}}],
			"ret":{"kind":"const","name":"M.Pair64","args":[]}
		},
		{
			"decl":"M.mixedEcho","module":"M","export":"m_mixed_echo",
			"params":[
				{"name":"p","type":{"kind":"const","name":"M.Pair64","args":[]}},
				{"name":"m","type":{"kind":"const","name":"M.MixedRev","args":[]}}
			],
			"ret":{"kind":"const","name":"M.MixedRev","args":[]}
		}
	]}`

	gotBytes, err := Generate("rich", testRecord(t, desc))
	if err != nil {
		t.Fatalf("Generate failed: %v", err)
	}
	got := string(gotBytes)

	if _, err := parser.ParseFile(token.NewFileSet(), "rich_gen.go", gotBytes, parser.AllErrors); err != nil {
		t.Fatalf("generated Go does not parse: %v\n%s", err, got)
	}

	// Unreferenced broken type must not be emitted.
	if strings.Contains(got, "UnusedBroken") {
		t.Fatalf("unreferenced type was emitted:\n%s", got)
	}

	// Deterministic sorting: MixedRev before Pair64.
	idxMixed := strings.Index(got, "type MixedRev struct {")
	idxPair := strings.Index(got, "type Pair64 struct {")
	if idxMixed < 0 || idxPair < 0 || idxMixed >= idxPair {
		t.Fatalf("expected MixedRev struct before Pair64 struct:\n%s", got)
	}

	for _, want := range []string{
		"BytesEcho func(a0 string, a1 []byte) ([]byte, error)",
		"OptRound func(a0 string, a1 *uint64, a2 []byte) (*uint64, error)",
		"PairSwap func(a0 Pair64) (Pair64, error)",
		"MixedEcho func(a0 Pair64, a1 MixedRev) (MixedRev, error)",
		// Declaration order preserved for MixedRev fields.
		"type MixedRev struct {\n\tD bool\n\tC uint8\n\tE uint16\n\tB uint32\n\tA uint64\n}",
		// ByteArray param + return.
		"v1, err := lean.NewByteArray(a1)",
		"return lean.ByteArray(result)",
		// Option UInt64 marshal/unmarshal helpers.
		"func marshal_Opt_UInt64(",
		"lean.Box(0)",
		"liblean.BoxUint64(*v)",
		"liblean.AllocCtor(1, 1, 0)",
		"liblean.CtorSet(c, 0, elem)",
		"func unmarshal_Opt_UInt64(",
		"lean.IsScalar(o)",
		"lean.Unbox(o)",
		"lean.Tag(o) != 1 || liblean.CtorNumObjs(o) != 1",
		"lean.Field(o, 0)",
		"readUInt64(",
		// Struct marshaling using exact verified offsets.
		"func marshal_MixedRev(",
		"liblean.AllocCtor(0, 0, 16)",
		"liblean.CtorSetUint8(c, 14, s0)",
		"liblean.CtorSetUint8(c, 15, v.C)",
		"liblean.CtorSetUint16(c, 12, v.E)",
		"liblean.CtorSetUint32(c, 8, v.B)",
		"liblean.CtorSetUint64(c, 0, v.A)",
		// Struct unmarshaling + Bool validation.
		"func unmarshal_MixedRev(",
		"bf0 := liblean.CtorGetUint8(o, 14)",
		"if bf0 > 1 {",
		"out.D = bf0 != 0",
		"out.C = liblean.CtorGetUint8(o, 15)",
		"out.E = liblean.CtorGetUint16(o, 12)",
		"out.B = liblean.CtorGetUint32(o, 8)",
		"out.A = liblean.CtorGetUint64(o, 0)",
		// Digest, manifest, verification, and isolated execution entrypoints.
		"const GeneratedABIDigest =",
		"var GeneratedSignatureManifest = SignatureManifest{",
		"func VerifyLibrary(",
		"func OpenVerified(",
		"func OpenIsolated(",
		"func ServeIsolated(",
		"func ServeIsolatedIfRequested()",
	} {
		if !strings.Contains(got, want) {
			t.Errorf("missing expected snippet %q in generated code:\n%s", want, got)
		}
	}
}

func TestGenerateRejections(t *testing.T) {
	mkDesc := func(typesJSON, declParamTy, declRetTy, paramTypeJSON, retTypeJSON string) string {
		if typesJSON == "" {
			typesJSON = "[]"
		}
		return `{"root":"M","modules":["M"],"policy":[],"axioms":[],"missing":[],"theorems":[],` +
			`"types":` + typesJSON + `,` +
			`"decls":[{"name":"M.f","params":[{"ty":"` + declParamTy + `"}],"type":"` + declRetTy + `"}],` +
			`"exports":[{"decl":"M.f","module":"M","export":"m_f",` +
			`"params":[{"name":"x","type":` + paramTypeJSON + `}],` +
			`"ret":` + retTypeJSON + `}]}`
	}

	u64Type := `{"kind":"const","name":"UInt64","args":[]}`
	baType := `{"kind":"const","name":"ByteArray","args":[]}`
	optU64 := `{"kind":"const","name":"Option","args":[{"kind":"const","name":"UInt64","args":[]}]}`
	sType := `{"kind":"const","name":"M.S","args":[]}`

	tests := []struct {
		name string
		raw  string
		want string
	}{
		{
			name: "bytearray_wrong_ir",
			raw:  mkDesc("", "tobject", "u64", baType, u64Type),
			want: "unsupported Lean type ByteArray",
		},
		{
			name: "bytearray_with_args",
			raw:  mkDesc("", "object", "u64", `{"kind":"const","name":"ByteArray","args":[{"kind":"const","name":"UInt8","args":[]}]}`, u64Type),
			want: "unsupported Lean type",
		},
		{
			name: "option_no_args",
			raw:  mkDesc("", "tobject", "u64", `{"kind":"const","name":"Option","args":[]}`, u64Type),
			want: "Option requires 1 type argument",
		},
		{
			name: "option_uint64_wrong_ir_object",
			raw:  mkDesc("", "object", "u64", optU64, u64Type),
			want: `with IR "object"`,
		},
		{
			name: "option_uint64_wrong_ret_ir",
			raw:  mkDesc("", "u64", "object", u64Type, optU64),
			want: `with IR "object"`,
		},
		{
			name: "higher_order_fun",
			raw:  mkDesc("", "object", "u64", `{"kind":"fun"}`, u64Type),
			want: "unsupported Lean type",
		},
		{
			name: "trivial_one_field_struct",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":0,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":8},"arity":1,
				"fields":[{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]}]}]
			}]`, "object", "u64", sType, u64Type),
			want: "trivial single-field representation",
		},
		{
			name: "trivial_one_field_struct_scalar_ir",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":0,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":8},"arity":1,
				"fields":[{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]}]}]
			}]`, "u64", "u64", sType, u64Type),
			want: `with IR "u64"`,
		},
		{
			name: "struct_erased_proof_field",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":16},"arity":3,
				"fields":[
					{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]},
					{"name":"b","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,8,"u64"]},
					{"name":"h","type":{"kind":"proof"},"layout":["erased"]}
				]}]
			}]`, "object", "u64", sType, u64Type),
			want: `layout "erased"`,
		},
		{
			name: "struct_void_field",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":8},"arity":2,
				"fields":[
					{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]},
					{"name":"u","type":{"kind":"const","name":"Unit","args":[]},"layout":["void"]}
				]}]
			}]`, "object", "u64", sType, u64Type),
			want: `layout "void"`,
		},
		{
			name: "struct_usize_field",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":1,"ssize":8},"arity":2,
				"fields":[
					{"name":"u","type":{"kind":"const","name":"USize","args":[]},"layout":["usize",0]},
					{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]}
				]}]
			}]`, "object", "u64", sType, u64Type),
			want: "has 1 usize fields",
		},
		{
			name: "empty_struct_tagged",
			raw: mkDesc(`[{
				"name":"M.S","ir":"tagged","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":0},"arity":0,"fields":[]}]
			}]`, "tagged", "u64", sType, u64Type),
			want: `with IR "tagged"`,
		},
		{
			name: "empty_struct_object",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":0},"arity":0,"fields":[]}]
			}]`, "object", "u64", sType, u64Type),
			want: "empty scalar payload",
		},
		{
			name: "recursive_struct",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":true,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":8},"arity":1,
				"fields":[{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]}]}]
			}]`, "object", "u64", sType, u64Type),
			want: "recursive",
		},
		{
			name: "parameterized_struct",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":1,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":8},"arity":1,
				"fields":[{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]}]}]
			}]`, "object", "u64", sType, u64Type),
			want: "parameterized",
		},
		{
			name: "indexed_struct",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":1,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":8},"arity":1,
				"fields":[{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]}]}]
			}]`, "object", "u64", sType, u64Type),
			want: "indexed",
		},
		{
			name: "parameterized_inductive",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":false,"params":1,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":8},"arity":1,
				"fields":[{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]}]}]
			}]`, "object", "u64", sType, u64Type),
			want: "parameterized",
		},
		{
			name: "indexed_inductive",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":false,"params":0,"indices":1,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":8},"arity":1,
				"fields":[{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]}]}]
			}]`, "object", "u64", sType, u64Type),
			want: "indexed",
		},
		{
			name: "struct_multi_ctor",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[
					{"name":"M.S.a","ctor":{"name":"M.S.a","cidx":0,"size":0,"usize":0,"ssize":8},"arity":1,
					"fields":[{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]}]},
					{"name":"M.S.b","ctor":{"name":"M.S.b","cidx":1,"size":0,"usize":0,"ssize":8},"arity":1,
					"fields":[{"name":"b","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]}]}
				]
			}]`, "object", "u64", sType, u64Type),
			want: "has 2 constructors",
		},
		{
			name: "struct_nonzero_cidx",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":1,"size":0,"usize":0,"ssize":16},"arity":2,
				"fields":[
					{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]},
					{"name":"b","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,8,"u64"]}
				]}]
			}]`, "object", "u64", sType, u64Type),
			want: "constructor index 1 is not 0",
		},
		{
			name: "struct_field_layout_mismatch",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":16},"arity":2,
				"fields":[
					{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",4,0,"u32"]},
					{"name":"b","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,8,"u64"]}
				]}]
			}]`, "object", "u64", sType, u64Type),
			want: "does not match UInt64",
		},
		{
			name: "struct_field_unsupported_sort",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":16},"arity":2,
				"fields":[
					{"name":"a","type":{"kind":"sort"},"layout":["scalar",8,0,"u64"]},
					{"name":"b","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,8,"u64"]}
				]}]
			}]`, "object", "u64", sType, u64Type),
			want: "unsupported type <sort>",
		},
		{
			name: "struct_offset_out_of_bounds",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":12},"arity":2,
				"fields":[
					{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]},
					{"name":"b","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,8,"u64"]}
				]}]
			}]`, "object", "u64", sType, u64Type),
			want: "out of bounds",
		},
		{
			name: "struct_overlapping_fields",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":16},"arity":2,
				"fields":[
					{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]},
					{"name":"b","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,4,"u64"]}
				]}]
			}]`, "object", "u64", sType, u64Type),
			want: "overlapping scalar fields",
		},
		{
			name: "struct_duplicate_go_field_name",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":16},"arity":2,
				"fields":[
					{"name":"foo","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]},
					{"name":"Foo","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,8,"u64"]}
				]}]
			}]`, "object", "u64", sType, u64Type),
			want: "duplicate Go field name Foo",
		},
		{
			name: "struct_reserved_go_name",
			raw: mkDesc(`[{
				"name":"M.Bindings","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.Bindings.mk","ctor":{"name":"M.Bindings.mk","cidx":0,"size":0,"usize":0,"ssize":16},"arity":2,
				"fields":[
					{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]},
					{"name":"b","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,8,"u64"]}
				]}]
			}]`, "object", "u64", `{"kind":"const","name":"M.Bindings","args":[]}`, u64Type),
			want: "collides with reserved Go name Bindings",
		},
		{
			name: "struct_duplicate_go_type_name",
			raw: `{"root":"M","modules":["M"],"policy":[],"axioms":[],"missing":[],"theorems":[],` +
				`"types":[` +
				`{"name":"M.A.Point","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,` +
				`"ctors":[{"name":"M.A.Point.mk","ctor":{"name":"M.A.Point.mk","cidx":0,"size":0,"usize":0,"ssize":16},"arity":2,` +
				`"fields":[{"name":"x","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]},{"name":"y","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,8,"u64"]}]}]},` +
				`{"name":"M.B.Point","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,` +
				`"ctors":[{"name":"M.B.Point.mk","ctor":{"name":"M.B.Point.mk","cidx":0,"size":0,"usize":0,"ssize":16},"arity":2,` +
				`"fields":[{"name":"x","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]},{"name":"y","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,8,"u64"]}]}]}` +
				`],` +
				`"decls":[{"name":"M.f","params":[{"ty":"object"}],"type":"object"}],` +
				`"exports":[{"decl":"M.f","module":"M","export":"m_f","params":[{"name":"a","type":{"kind":"const","name":"M.A.Point","args":[]}}],"ret":{"kind":"const","name":"M.B.Point","args":[]}}]}`,
			want: "duplicate Go type name Point",
		},
		{
			name: "struct_arity_mismatch",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":16},"arity":3,
				"fields":[
					{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]},
					{"name":"b","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,8,"u64"]}
				]}]
			}]`, "object", "u64", sType, u64Type),
			want: "arity 3 does not match 2 fields",
		},
		{
			name: "struct_negative_offset",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":16},"arity":2,
				"fields":[
					{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,-1,"u64"]},
					{"name":"b","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,8,"u64"]}
				]}]
			}]`, "object", "u64", sType, u64Type),
			want: "out of bounds",
		},
		{
			name: "struct_duplicate_typedef",
			raw: mkDesc(`[
				{"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":8},"arity":1,
				"fields":[{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]}]}]},
				{"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":8},"arity":1,
				"fields":[{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]}]}]}
			]`, "object", "u64", sType, u64Type),
			want: "duplicate type definition M.S",
		},
		{
			name: "nullary_bytearray",
			raw: `{"root":"M","modules":["M"],"types":[],"policy":[],"axioms":[],"missing":[],"theorems":[],` +
				`"decls":[{"name":"M.c","params":[],"type":"object"}],` +
				`"exports":[{"decl":"M.c","module":"M","export":"m_c","params":[],"ret":{"kind":"const","name":"ByteArray","args":[]}}]}`,
			want: "nullary export",
		},
		{
			name: "struct_scalar_size_exceeds_max",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":1024},"arity":2,
				"fields":[
					{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]},
					{"name":"b","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,1016,"u64"]}
				]}]
			}]`, "object", "u64", sType, u64Type),
			want: "scalar size 1024 exceeds maximum 1023",
		},
		{
			name: "struct_misaligned_u64",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":16},"arity":2,
				"fields":[
					{"name":"a","type":{"kind":"const","name":"UInt32","args":[]},"layout":["scalar",4,0,"u32"]},
					{"name":"b","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,4,"u64"]}
				]}]
			}]`, "object", "u64", sType, u64Type),
			want: "offset 4 is not 8-byte aligned",
		},
		{
			name: "struct_misaligned_u32",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":8},"arity":2,
				"fields":[
					{"name":"a","type":{"kind":"const","name":"UInt16","args":[]},"layout":["scalar",2,0,"u16"]},
					{"name":"b","type":{"kind":"const","name":"UInt32","args":[]},"layout":["scalar",4,2,"u32"]}
				]}]
			}]`, "object", "u64", sType, u64Type),
			want: "offset 2 is not 4-byte aligned",
		},
		{
			name: "struct_misaligned_u16",
			raw: mkDesc(`[{
				"name":"M.S","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.S.mk","ctor":{"name":"M.S.mk","cidx":0,"size":0,"usize":0,"ssize":4},"arity":2,
				"fields":[
					{"name":"a","type":{"kind":"const","name":"UInt8","args":[]},"layout":["scalar",1,0,"u8"]},
					{"name":"b","type":{"kind":"const","name":"UInt16","args":[]},"layout":["scalar",2,1,"u16"]}
				]}]
			}]`, "object", "u64", sType, u64Type),
			want: "offset 1 is not 2-byte aligned",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got, err := Generate("example", testRecord(t, tc.raw))
			if err == nil {
				t.Fatalf("expected error containing %q, got success:\n%s", tc.want, string(got))
			}
			if !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("got error %q, want substring %q", err.Error(), tc.want)
			}
		})
	}
}

func TestGenerateMaxScalarSizeBoundary(t *testing.T) {
	// LEAN_MAX_CTOR_SCALARS_SIZE is 1023; verify generation succeeds at the
	// exact maximum without initializing or allocating in the Lean runtime.
	const desc = `{
		"root":"M","modules":["M"],"policy":[],"axioms":[],"missing":[],"theorems":[],
		"types":[{
			"name":"M.MaxScalars",
			"ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
			"ctors":[{
				"name":"M.MaxScalars.mk",
				"ctor":{"name":"M.MaxScalars.mk","cidx":0,"size":0,"usize":0,"ssize":1023},
				"arity":5,
				"fields":[
					{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]},
					{"name":"b","type":{"kind":"const","name":"UInt32","args":[]},"layout":["scalar",4,1016,"u32"]},
					{"name":"c","type":{"kind":"const","name":"UInt16","args":[]},"layout":["scalar",2,1020,"u16"]},
					{"name":"d","type":{"kind":"const","name":"UInt8","args":[]},"layout":["scalar",1,1022,"u8"]},
					{"name":"flag","type":{"kind":"const","name":"Bool","args":[]},"layout":["scalar",1,1015,"u8"]}
				]
			}]
		}],
		"decls":[{"name":"M.echo","params":[{"ty":"object"}],"type":"object"}],
		"exports":[{
			"decl":"M.echo","module":"M","export":"m_echo",
			"params":[{"name":"x","type":{"kind":"const","name":"M.MaxScalars","args":[]}}],
			"ret":{"kind":"const","name":"M.MaxScalars","args":[]}
		}]
	}`

	got, err := Generate("boundary", testRecord(t, desc))
	if err != nil {
		t.Fatalf("Generate at ssize=1023 failed: %v", err)
	}
	if _, err := parser.ParseFile(token.NewFileSet(), "boundary_gen.go", got, parser.AllErrors); err != nil {
		t.Fatalf("generated Go does not parse: %v\n%s", err, got)
	}
	if !strings.Contains(string(got), "liblean.AllocCtor(0, 0, 1023)") {
		t.Fatalf("expected AllocCtor(0, 0, 1023) in generated output:\n%s", got)
	}
}

func TestGenerateCompileMinimalSubsets(t *testing.T) {
	cases := []struct {
		name string
		raw  string
	}{
		{
			name: "string_only",
			raw: `{"root":"M","modules":["M"],"types":[],"policy":[],"axioms":[],"missing":[],"theorems":[],
			"decls":[{"name":"M.greet","params":[{"ty":"object"}],"type":"object"},
			         {"name":"M.add","params":[{"ty":"u64"},{"ty":"u64"}],"type":"u64"}],
			"exports":[{"decl":"M.greet","module":"M","export":"m_greet","params":[{"name":"s","type":{"kind":"const","name":"String","args":[]}}],"ret":{"kind":"const","name":"String","args":[]}},
			           {"decl":"M.add","module":"M","export":"m_add","params":[{"name":"a","type":{"kind":"const","name":"UInt64","args":[]}},{"name":"b","type":{"kind":"const","name":"UInt64","args":[]}}],"ret":{"kind":"const","name":"UInt64","args":[]}}]}`,
		},
		{
			name: "bytearray_only",
			raw: `{"root":"M","modules":["M"],"types":[],"policy":[],"axioms":[],"missing":[],"theorems":[],
			"decls":[{"name":"M.echo","params":[{"ty":"object"}],"type":"object"}],
			"exports":[{"decl":"M.echo","module":"M","export":"m_echo","params":[{"name":"b","type":{"kind":"const","name":"ByteArray","args":[]}}],"ret":{"kind":"const","name":"ByteArray","args":[]}}]}`,
		},
		{
			name: "nat_int_only",
			raw: `{"root":"M","modules":["M"],"types":[],"policy":[],"axioms":[],"missing":[],"theorems":[],
			"decls":[{"name":"M.f","params":[{"ty":"tobject"},{"ty":"tobject"}],"type":"tobject"}],
			"exports":[{"decl":"M.f","module":"M","export":"m_f","params":[{"name":"n","type":{"kind":"const","name":"Nat","args":[]}},{"name":"i","type":{"kind":"const","name":"Int","args":[]}}],"ret":{"kind":"const","name":"Int","args":[]}}]}`,
		},
		{
			name: "float_only",
			raw: `{"root":"M","modules":["M"],"types":[],"policy":[],"axioms":[],"missing":[],"theorems":[],
			"decls":[{"name":"M.f","params":[{"ty":"float"},{"ty":"float32"}],"type":"float"}],
			"exports":[{"decl":"M.f","module":"M","export":"m_f","params":[{"name":"a","type":{"kind":"const","name":"Float","args":[]}},{"name":"b","type":{"kind":"const","name":"Float32","args":[]}}],"ret":{"kind":"const","name":"Float","args":[]}}]}`,
		},
		{
			name: "struct_only",
			raw: `{"root":"M","modules":["M"],"policy":[],"axioms":[],"missing":[],"theorems":[],
			"types":[{"name":"M.Pair","ir":"object","structure":true,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.Pair.mk","ctor":{"name":"M.Pair.mk","cidx":0,"size":0,"usize":0,"ssize":16},"arity":2,
				"fields":[{"name":"a","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]},
				          {"name":"b","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,8,"u64"]}]}]}],
			"decls":[{"name":"M.f","params":[{"ty":"object"}],"type":"object"}],
			"exports":[{"decl":"M.f","module":"M","export":"m_f","params":[{"name":"p","type":{"kind":"const","name":"M.Pair","args":[]}}],"ret":{"kind":"const","name":"M.Pair","args":[]}}]}`,
		},
		{
			name: "enum_only",
			raw: `{"root":"M","modules":["M"],"policy":[],"axioms":[],"missing":[],"theorems":[],
			"types":[{"name":"M.Color","ir":"u8","structure":false,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.Color.red","ctor":{"name":"M.Color.red","cidx":0,"size":0,"usize":0,"ssize":0},"arity":0,"fields":[]},
				         {"name":"M.Color.blue","ctor":{"name":"M.Color.blue","cidx":1,"size":0,"usize":0,"ssize":0},"arity":0,"fields":[]}]}],
			"decls":[{"name":"M.f","params":[{"ty":"u8"}],"type":"u8"}],
			"exports":[{"decl":"M.f","module":"M","export":"m_f","params":[{"name":"c","type":{"kind":"const","name":"M.Color","args":[]}}],"ret":{"kind":"const","name":"M.Color","args":[]}}]}`,
		},
		{
			name: "inductive_only",
			raw: `{"root":"M","modules":["M"],"policy":[],"axioms":[],"missing":[],"theorems":[],
			"types":[{"name":"M.Choice","ir":"tobject","structure":false,"params":0,"indices":0,"recursive":false,"trivial":null,
				"ctors":[{"name":"M.Choice.a","ctor":{"name":"M.Choice.a","cidx":0,"size":0,"usize":0,"ssize":8},"arity":1,
				          "fields":[{"name":"x","type":{"kind":"const","name":"UInt64","args":[]},"layout":["scalar",8,0,"u64"]}]},
				         {"name":"M.Choice.none","ctor":{"name":"M.Choice.none","cidx":1,"size":0,"usize":0,"ssize":0},"arity":0,"fields":[]}]}],
			"decls":[{"name":"M.f","params":[{"ty":"tobject"}],"type":"tobject"}],
			"exports":[{"decl":"M.f","module":"M","export":"m_f","params":[{"name":"c","type":{"kind":"const","name":"M.Choice","args":[]}}],"ret":{"kind":"const","name":"M.Choice","args":[]}}]}`,
		},
	}

	root, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	list := exec.CommandContext(t.Context(), "go", "list", "-m", "-f", "{{.Version}}", "github.com/ebitengine/purego")
	list.Dir = root
	list.Env = append(os.Environ(), "GOWORK=off")
	puregoOut, err := list.Output()
	if err != nil {
		t.Fatalf("go list purego: %v", err)
	}
	puregoVer := strings.TrimSpace(string(puregoOut))
	goSum, err := os.ReadFile(filepath.Join(root, "go.sum"))
	if err != nil {
		t.Fatal(err)
	}

	workDir := t.TempDir()
	goMod := fmt.Sprintf("module bindcompile\n\ngo 1.25.0\n\nrequire (\n\tgithub.com/tmc/golean v0.0.0\n\tgithub.com/ebitengine/purego %s\n)\n\nreplace github.com/tmc/golean => %s\n", puregoVer, root)
	if err := os.WriteFile(filepath.Join(workDir, "go.mod"), []byte(goMod), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(workDir, "go.sum"), goSum, 0600); err != nil {
		t.Fatal(err)
	}

	for _, tc := range cases {
		src, err := Generate(tc.name, testRecord(t, tc.raw))
		if err != nil {
			t.Fatalf("%s: Generate: %v", tc.name, err)
		}
		pkgDir := filepath.Join(workDir, tc.name)
		if err := os.MkdirAll(pkgDir, 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(pkgDir, "gen.go"), src, 0600); err != nil {
			t.Fatal(err)
		}
	}

	build := exec.CommandContext(t.Context(), "go", "build", "-mod=readonly", "./...")
	build.Dir = workDir
	build.Env = append(os.Environ(), "GOWORK=off", "CGO_ENABLED=0")
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("generated minimal packages failed to compile: %v\n%s", err, out)
	}
}

func TestGenerateEnumCleanupAfterHeapParam(t *testing.T) {
	const desc = `{
		"root":"M","modules":["M"],"policy":[],"axioms":[],"missing":[],"theorems":[],
		"types":[{
			"name":"M.Color","ir":"u8","structure":false,"params":0,"indices":0,"recursive":false,"trivial":null,
			"ctors":[
				{"name":"M.Color.red","ctor":{"name":"M.Color.red","cidx":0,"size":0,"usize":0,"ssize":0},"arity":0,"fields":[]},
				{"name":"M.Color.blue","ctor":{"name":"M.Color.blue","cidx":1,"size":0,"usize":0,"ssize":0},"arity":0,"fields":[]}
			]
		}],
		"decls":[{"name":"M.tag","params":[{"ty":"object"},{"ty":"u8"}],"type":"u64"}],
		"exports":[{"decl":"M.tag","module":"M","export":"m_tag",
			"params":[
				{"name":"s","type":{"kind":"const","name":"String","args":[]}},
				{"name":"c","type":{"kind":"const","name":"M.Color","args":[]}}
			],
			"ret":{"kind":"const","name":"UInt64","args":[]}}]
	}`
	srcBytes, err := Generate("enumleak", testRecord(t, desc))
	if err != nil {
		t.Fatalf("Generate: %v", err)
	}
	src := string(srcBytes)
	want := "if !a1.Valid() {\n\t\t\tlean.Dec(v0)\n\t\t\treturn 0, fmt.Errorf(\"invalid Color value %d\", a1)\n\t\t}"
	if !strings.Contains(src, want) {
		t.Fatalf("expected %q in generated code:\n%s", want, src)
	}
}
