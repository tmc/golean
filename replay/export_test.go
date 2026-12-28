package replay

import (
	"fmt"
	"strings"
	"testing"
)

func ExampleCheckExport() {
	const data = `{"in":1,"str":{"pre":0,"str":"exampleThm"}}
{"thm":{"name":1}}`
	fmt.Println(CheckExport(strings.NewReader(data), []string{"exampleThm", "missing"}))
	// Output: export missing theorem missing
}

func TestCheckExport(t *testing.T) {
	const names = `{"meta":{}}
{"in":1,"str":{"pre":0,"str":"A"}}
{"in":2,"str":{"pre":1,"str":"present"}}
{"in":3,"str":{"pre":1,"str":"other"}}
{"in":4,"str":{"pre":1,"str":"a.b"}}
`
	const one = names + `{"thm":{"name":2}}
`
	const both = one + `{"thm":{"name":4}}
`
	present := []string{"A.present"}
	for _, tt := range []struct {
		name, data string
		targets    []string
		wantErr    string
	}{
		{"none", one, nil, "no theorems requested"},
		{"empty", "", present, "missing theorem A.present"},
		{"name only", names, present, "missing theorem A.present"},
		{"reference", names + `{"const":{"name":2,"us":[]},"ie":1}`, present, "missing theorem A.present"},
		{"axiom", names + `{"axiom":{"name":2}}`, present, "missing theorem A.present"},
		{"present", one, present, ""},
		{"partial", one, []string{"A.present", "A.other"}, "missing theorem A.other"},
		{"quoted", both, []string{"A.«a.b»", "A.present"}, ""},
		{"different components", both, []string{"A.a.b"}, "missing theorem A.a.b"},
		{"suffix", one, []string{"present"}, "missing theorem present"},
		{"empty component", one, []string{"A..present"}, "invalid theorem name"},
		{"unclosed", one, []string{"A.«present"}, "invalid theorem name"},
		{"malformed tail", one + "{", present, "decode export"},
		{"unknown theorem", one + `{"thm":{"name":99}}`, present, "invalid export theorem"},
		{"name alias", one + `{"in":2,"str":{"pre":1,"str":"alias"}}`, []string{"A.alias"}, "invalid export name"},
		{"numeric", names + `{"in":5,"num":{"pre":1,"i":1}}
{"thm":{"name":5}}`, []string{"A.«1»"}, "missing theorem"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			err := CheckExport(strings.NewReader(tt.data), tt.targets)
			if tt.wantErr == "" && err != nil || tt.wantErr != "" && (err == nil || !strings.Contains(err.Error(), tt.wantErr)) {
				t.Fatalf("CheckExport = %v, want error containing %q", err, tt.wantErr)
			}
		})
	}
}
