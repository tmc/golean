package bind

import (
	"fmt"
	"go/parser"
	"go/token"
	"strings"
	"testing"
)

func TestContainerSignatures(t *testing.T) {
	const (
		u32  = `{"kind":"const","name":"UInt32"}`
		u64  = `{"kind":"const","name":"UInt64"}`
		i64  = `{"kind":"const","name":"Int64"}`
		b    = `{"kind":"const","name":"Bool"}`
		flt  = `{"kind":"const","name":"Float"}`
		f32  = `{"kind":"const","name":"Float32"}`
		str  = `{"kind":"const","name":"String"}`
		nat  = `{"kind":"const","name":"Nat"}`
		z    = `{"kind":"const","name":"Int"}`
		unit = `{"kind":"const","name":"PUnit"}`
		ioE  = `{"kind":"const","name":"IO.Error"}`
		ioW  = `{"kind":"const","name":"IO.RealWorld"}`
	)
	app := func(name string, args ...string) string {
		return fmt.Sprintf(`{"kind":"const","name":%q,"args":[%s]}`, name, strings.Join(args, ","))
	}
	array := app("Array", u64)
	words := app("Array", str)
	head := app("Except", str, u64)
	ioVoid := app("ST.Internal.Void", ioW)
	for _, tc := range []struct {
		name, params, result, paramIRs, resultIR, signature, problem string
	}{
		{"array", array, array, `"object"`, "object", "F func(a0 []uint64) ([]uint64, error)", ""},
		{"checked", array, head, `"object"`, "object", "F func(a0 []uint64) (uint64, error)", ""},
		{"words", words, app("Except", str, words), `"object"`, "object", "F func(a0 []string) ([]string, error)", ""},
		{"element", app("Array", b), head, `"object"`, "object", "F func(a0 []bool) (uint64, error)", ""},
		{"nested", app("Array", array), head, `"object"`, "object", "F func(a0 [][]uint64) (uint64, error)", ""},
		{"list_tobject", app("List", str), app("List", u32), `"tobject"`, "tobject", "F func(a0 []string) ([]uint32, error)", ""},
		{"list_object", app("List", str), app("List", u32), `"object"`, "object", "F func(a0 []string) ([]uint32, error)", ""},
		{"prod_nat_int", app("Prod", nat, z), app("Sum", flt, f32), `"object"`, "object", "F func(a0 Prod_Nat_Int) (Sum_Float_Float32, error)", ""},
		{"option_list", app("Option", app("List", i64)), app("Option", app("Array", b)), `"tobject"`, "tobject", "F func(a0 *[]int64) (*[]bool, error)", ""},
		{"except_typed", array, app("Except", u64, u64), `"object"`, "object", "F func(a0 []uint64) (uint64, error)", ""},
		{"array IR", array, head, `"tobject"`, "object", "", "expected Array"},
		{"result IR", words, head, `"object"`, "u64", "", "expected Except"},
		{"missing element", app("Array"), head, `"object"`, "object", "", "expected Array"},
		{"extra element", app("Array", str, str), head, `"object"`, "object", "", "expected Array"},
		{"missing success", array, app("Except", str), `"object"`, "object", "", "expected Except"},
		{"success type", array, app("Except", str, head), `"object"`, "object", "", "only as a result"},
		{"except input", head, head, `"object"`, "object", "", "only as a result"},
		{
			name:      "io_u64",
			params:    u64 + "," + ioVoid,
			result:    app("EST.Out", ioE, ioW, u64),
			paramIRs:  `"u64","void"`,
			resultIR:  "object",
			signature: "F func(a0 uint64) (uint64, error)",
		},
		{
			name:      "io_unit_noarg",
			params:    ioVoid,
			result:    app("EST.Out", ioE, ioW, unit),
			paramIRs:  `"void"`,
			resultIR:  "object",
			signature: "F func() error",
		},
		{
			name:     "non_io_void_param",
			params:   ioVoid,
			result:   u64,
			paramIRs: `"void"`,
			resultIR: "u64",
			problem:  "unsupported Lean type",
		},
	} {
		t.Run(tc.name, func(t *testing.T) {
			paramTypes := strings.Split(tc.params, ",")
			var expParams []string
			for i, pt := range paramTypes {
				expParams = append(expParams, fmt.Sprintf(`{"name":"x%d","type":%s}`, i, pt))
			}
			// Re-assemble valid JSON array of params when nested args contain commas.
			expParamsJSON := "[" + tc.params + "]"
			var parsedParams []jsonDummy
			_ = parsedParams
			_ = expParams
			irParams := "[" + strings.Join(func() []string {
				var out []string
				for _, ir := range strings.Split(tc.paramIRs, ",") {
					out = append(out, `{"ty":`+ir+`}`)
				}
				return out
			}(), ",") + "]"

			raw := fmt.Sprintf(`{"root":"M","modules":["M"],"types":[],"policy":[],"axioms":[],"missing":[],"theorems":[],
			"decls":[{"name":"M.f","params":%s,"type":%q}],
			"exports":[{"decl":"M.f","module":"M","export":"m_f","params":%s,"ret":%s}]}`,
				irParams, tc.resultIR, wrapParamsJSON(tc.params), tc.result)
			_ = expParamsJSON
			src, err := Generate("m", testRecord(t, raw))
			if tc.problem != "" {
				if err == nil || !strings.Contains(err.Error(), tc.problem) {
					t.Fatalf("Generate error = %v, want %q", err, tc.problem)
				}
				return
			}
			if err != nil {
				t.Fatal(err)
			}
			if _, err := parser.ParseFile(token.NewFileSet(), "m_gen.go", src, parser.AllErrors); err != nil {
				t.Fatalf("generated code does not parse: %v\n%s", err, src)
			}
			if !strings.Contains(string(src), tc.signature) {
				t.Fatalf("missing signature %q in %s", tc.signature, src)
			}
		})
	}
}

type jsonDummy struct{}

func wrapParamsJSON(params string) string {
	// Split top-level JSON objects in params.
	var items []string
	depth := 0
	start := 0
	inStr := false
	esc := false
	for i := 0; i < len(params); i++ {
		c := params[i]
		if esc {
			esc = false
			continue
		}
		if c == '\\' && inStr {
			esc = true
			continue
		}
		if c == '"' {
			inStr = !inStr
			continue
		}
		if inStr {
			continue
		}
		switch c {
		case '{', '[':
			depth++
		case '}', ']':
			depth--
		case ',':
			if depth == 0 {
				items = append(items, params[start:i])
				start = i + 1
			}
		}
	}
	items = append(items, params[start:])
	var out []string
	for i, it := range items {
		out = append(out, fmt.Sprintf(`{"name":"a%d","type":%s}`, i, it))
	}
	return "[" + strings.Join(out, ",") + "]"
}
