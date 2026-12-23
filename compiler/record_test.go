package compiler

import (
	"context"
	"encoding/json"
	"fmt"
	"testing"

	"github.com/tmc/golean/toolchain"
)

const fixture = `{"root":"M","modules":["M"],"exports":[],"decls":[],"policy":[],"types":[],"missing":[],"theorems":[],"axioms":[],"extra":1}`

func ExampleRecord_Decode() {
	r := Record{Schema: 1, Root: "M", Raw: json.RawMessage(fixture)}
	d, err := r.Decode()
	fmt.Println(d.Root, err)
	// Output: M <nil>
}

func TestDecode(t *testing.T) {
	for _, r := range []Record{{Schema: 2, Root: "M", Raw: []byte(fixture)}, {Schema: 1, Root: "X", Raw: []byte(fixture)}, {Schema: 1, Root: "M", Raw: []byte(`{"root":"M"}`)}} {
		if _, err := r.Decode(); err == nil {
			t.Fatal("accepted invalid record")
		}
	}
	for _, l := range []string{`["unknown"]`, `["void",1]`, `["object"]`} {
		var layout Layout
		if json.Unmarshal([]byte(l), &layout) == nil {
			t.Fatalf("accepted %s", l)
		}
	}
}

func ExampleInspect() {
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	_, err := Inspect(ctx, toolchain.Toolchain{}, ".", "Example")
	fmt.Println(err != nil)
	// Output: true
}
