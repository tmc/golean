package bind

import (
	"fmt"
	"strings"
	"testing"
)

func TestContainerSignatures(t *testing.T) {
	const (
		u64 = `{"kind":"const","name":"UInt64"}`
		str = `{"kind":"const","name":"String"}`
	)
	app := func(name string, args ...string) string {
		return fmt.Sprintf(`{"kind":"const","name":%q,"args":[%s]}`, name, strings.Join(args, ","))
	}
	array := app("Array", u64)
	words := app("Array", str)
	head := app("Except", str, u64)
	for _, tc := range []struct {
		name, param, result, paramIR, resultIR, signature, problem string
	}{
		{"array", array, array, "object", "object", "F func(a0 []uint64) ([]uint64, error)", ""},
		{"checked", array, head, "object", "object", "F func(a0 []uint64) (uint64, error)", ""},
		{"words", words, app("Except", str, words), "object", "object", "F func(a0 []string) ([]string, error)", ""},
		{"array IR", array, head, "tobject", "object", "", "expected Array"},
		{"result IR", words, head, "object", "u64", "", "expected Except"},
		{"element", app("Array", app("Bool")), head, "object", "object", "", "expected Array"},
		{"nested", app("Array", array), head, "object", "object", "", "expected Array"},
		{"missing element", app("Array"), head, "object", "object", "", "expected Array"},
		{"extra element", app("Array", str, str), head, "object", "object", "", "expected Array"},
		{"error type", array, app("Except", u64, u64), "object", "object", "", "expected Except"},
		{"missing success", array, app("Except", str), "object", "object", "", "expected Except"},
		{"success type", array, app("Except", str, head), "object", "object", "", "unsupported Except success"},
		{"except input", head, head, "object", "object", "", "only as a result"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			raw := fmt.Sprintf(`{"root":"M","modules":["M"],"types":[],"policy":[],"axioms":[],"missing":[],"theorems":[],
			"decls":[{"name":"M.f","params":[{"ty":%q}],"type":%q}],
			"exports":[{"decl":"M.f","module":"M","export":"m_f","params":[{"name":"x","type":%s}],"ret":%s}]}`,
				tc.paramIR, tc.resultIR, tc.param, tc.result)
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
			if !strings.Contains(string(src), tc.signature) {
				t.Fatalf("missing signature %q in %s", tc.signature, src)
			}
		})
	}
}
