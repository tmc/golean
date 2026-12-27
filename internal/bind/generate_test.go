package bind

import (
	"encoding/json"
	"strings"
	"testing"

	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/liblean"
	"github.com/tmc/golean/toolchain"
)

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
