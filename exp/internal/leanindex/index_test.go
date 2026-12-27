package leanindex

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/tmc/golean/toolchain"
)

func ExampleIndex_References() {
	x := Index{Declarations: map[string]Record{"A.thm": {TypeUses: []string{"B.f"}}}}
	fmt.Println(x.References("B.f"))
	// Output: [A.thm]
}

func ExampleRecord_Dependencies() {
	r := Record{TypeUses: []string{"Nat"}, BodyUses: []string{"Nat", "A.f"}}
	fmt.Println(r.Dependencies())
	// Output: [A.f Nat]
}

func fixture() *Index {
	h := strings.Repeat("a", 64)
	return &Index{Schema: schema, GoLean: "v1", Toolchain: toolchain.Identity{Release: "v4", Revision: "abc", Digest: h}, Query: h, Build: h, Sources: h, Modules: []string{"A"}, Declarations: map[string]Record{"A.f": {Module: "A", File: "A.lean", Kind: "def", Type: "Nat", Statement: h, Body: h, Axioms: []string{}, TypeUses: []string{"Nat"}, BodyUses: []string{}}}}
}

func TestRoundTrip(t *testing.T) {
	x := fixture()
	file := filepath.Join(t.TempDir(), "baseline.json")
	if err := x.Save(file); err != nil {
		t.Fatal(err)
	}
	delete(x.Declarations, "A.f")
	if x.Save(file) == nil {
		t.Fatal("saved empty index")
	}
	b, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	y, err := Decode(b)
	if err != nil {
		t.Fatal(err)
	}
	if got := fixture().Changes(y); len(got) != 0 {
		t.Fatal(got)
	}
	if _, err := Decode(append(b, b...)); err == nil {
		t.Fatal("accepted trailing record")
	}
	if got := y.Changes(x); !slices.Equal(got, []string{"A.f removed"}) {
		t.Fatal(got)
	}
}

func TestRecord(t *testing.T) {
	for _, tc := range []struct {
		label  string
		change func(*Record)
		reject bool
	}{
		{"statement", func(r *Record) { r.Statement = strings.Repeat("b", 64) }, false},
		{"body", func(r *Record) { r.Body = strings.Repeat("b", 64) }, false},
		{"axioms", func(r *Record) { r.Axioms = []string{"sorryAx"} }, false},
		{"body dependencies", func(r *Record) { r.BodyUses = []string{"B.f"} }, false},
		{"implementation", func(r *Record) { r.Unsafe = true }, false},
		{"missing body", func(r *Record) { r.Body = "" }, true},
		{"missing axioms", func(r *Record) { r.Axioms = nil }, true},
		{"missing file", func(r *Record) { r.File = "" }, true},
	} {
		t.Run(tc.label, func(t *testing.T) {
			y := fixture()
			r := y.Declarations["A.f"]
			tc.change(&r)
			y.Declarations["A.f"] = r
			b, err := json.Marshal(y)
			if err != nil {
				t.Fatal(err)
			}
			_, err = Decode(b)
			if (err != nil) != tc.reject {
				t.Fatalf("decode: %v", err)
			}
			if !tc.reject {
				got := fixture().Changes(y)
				if len(got) != 1 || !strings.Contains(got[0], "A.f "+tc.label+" changed") {
					t.Fatal(got)
				}
			}
		})
	}
}

func ExampleIndex_ModuleDependencies() {
	x := Index{Modules: []string{"A", "B"}, Declarations: map[string]Record{
		"B.f": {Module: "B"},
		"A.g": {Module: "A", BodyUses: []string{"B.f", "Nat"}},
	}}
	modules, err := x.ModuleDependencies("A")
	fmt.Println(modules, err)
	// Output: [B] <nil>
}
