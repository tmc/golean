package source

import (
	"strings"
	"testing"
)

func TestFileRender(t *testing.T) {
	f := File{
		HeaderComment: "Generated proof module.",
		Imports:       []string{"Spec", "Machine"},
		Opens:         []string{"Machine"},
		Namespace:     "Go2TS",
		Decls: []Decl{
			Def{
				Doc:    "Identity helper.",
				Name:   "idNat",
				Params: []Param{{Name: "n", Type: "Nat"}},
				Type:   "Nat",
				Body:   "n",
			},
			Theorem{
				Name: "idNat_eq",
				Params: []Param{
					{Name: "α", Type: "Type", Binder: BinderImplicit},
					{Name: "n", Type: "Nat"},
				},
				Type:  "idNat n = n",
				Proof: "by\n  rfl",
			},
			Example{
				Type:  "idNat 3 = 3",
				Proof: "by rfl",
			},
		},
	}
	got, err := f.Render()
	if err != nil {
		t.Fatal(err)
	}
	for _, want := range []string{
		"-- Generated proof module.",
		"import Spec",
		"import Machine",
		"open Machine",
		"namespace Go2TS",
		"def idNat (n : Nat) : Nat := n",
		"theorem idNat_eq {α : Type} (n : Nat) : idNat n = n :=",
		"example : idNat 3 = 3 := by rfl",
		"end Go2TS",
	} {
		if !strings.Contains(got, want) {
			t.Errorf("rendered file missing %q:\n%s", want, got)
		}
	}
	if Digest(got) != Digest(got) || len(Digest(got)) != 64 {
		t.Fatalf("unexpected digest %q", Digest(got))
	}
}

func TestFileValidation(t *testing.T) {
	bad := []File{
		{Imports: []string{"Bad Module"}},
		{Namespace: "123Bad"},
		{Decls: []Decl{Theorem{Name: "foo", Proof: "rfl"}}},
		{Decls: []Decl{Theorem{Name: "foo bar", Type: "True", Proof: "trivial"}}},
		{Decls: []Decl{Def{Name: "x", Type: "Nat"}}},
	}
	for i, f := range bad {
		if _, err := f.Render(); err == nil {
			t.Errorf("case %d: accepted invalid file %+v", i, f)
		}
	}
}
