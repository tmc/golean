package environment

import (
	"slices"
	"testing"
)

func TestCanonicalTypeHash(t *testing.T) {
	// ∀ (x : Nat), x = x  vs  ∀ (y : Nat), y = y (with metadata wrapper)
	exprA := []Node{
		{Kind: "const", Value: "Nat []"},
		{Kind: "const", Value: "Eq [1]"},
		{Kind: "app", Args: []int{1, 0}},
		{Kind: "bvar", Value: "0"},
		{Kind: "app", Args: []int{2, 3}},
		{Kind: "app", Args: []int{4, 3}},
		{Kind: "forall", Value: "default x", Args: []int{0, 5}},
	}
	exprB := []Node{
		{Kind: "const", Value: "Nat []"},
		{Kind: "const", Value: "Eq [1]"},
		{Kind: "app", Args: []int{1, 0}},
		{Kind: "bvar", Value: "0"},
		{Kind: "metadata", Args: []int{3}},
		{Kind: "app", Args: []int{2, 4}},
		{Kind: "app", Args: []int{5, 3}},
		{Kind: "forall", Value: "default y", Args: []int{0, 6}},
	}
	// Different binder info (implicit vs default) MUST change hash.
	exprImplicit := slices.Clone(exprA)
	exprImplicit[6] = Node{Kind: "forall", Value: "implicit x", Args: []int{0, 5}}

	hA, err := CanonicalTypeHash(nil, exprA)
	if err != nil {
		t.Fatal(err)
	}
	hB, err := CanonicalTypeHash(nil, exprB)
	if err != nil {
		t.Fatal(err)
	}
	if hA != hB {
		t.Fatalf("alpha-equivalent expressions have different canonical hashes: %s vs %s", hA, hB)
	}
	eA, err := ExactTypeHash(nil, exprA)
	if err != nil {
		t.Fatal(err)
	}
	eB, err := ExactTypeHash(nil, exprB)
	if err != nil {
		t.Fatal(err)
	}
	if eA == eB {
		t.Fatal("ExactTypeHash failed to distinguish different binder names/metadata")
	}
	hImp, err := CanonicalTypeHash(nil, exprImplicit)
	if err != nil {
		t.Fatal(err)
	}
	if hImp == hA {
		t.Fatal("CanonicalTypeHash failed to distinguish implicit vs default binder")
	}

	// Universe parameter alpha-renaming: u -> v should match canonically.
	uA := []Node{
		{Kind: "sort", Value: "u+1"},
		{Kind: "const", Value: "List [u]"},
		{Kind: "app", Args: []int{1, 0}},
	}
	uB := []Node{
		{Kind: "sort", Value: "v+1"},
		{Kind: "const", Value: "List [v]"},
		{Kind: "app", Args: []int{1, 0}},
	}
	huA, err := CanonicalTypeHash([]string{"u"}, uA)
	if err != nil {
		t.Fatal(err)
	}
	huB, err := CanonicalTypeHash([]string{"v"}, uB)
	if err != nil {
		t.Fatal(err)
	}
	if huA != huB {
		t.Fatalf("universe-renamed expressions have different canonical hashes: %s vs %s", huA, huB)
	}

	// Cycle detection.
	cycle := []Node{{Kind: "app", Args: []int{0, 0}}}
	if _, err := CanonicalTypeHash(nil, cycle); err == nil {
		t.Fatal("accepted cyclic expression DAG")
	}
}

func TestUnicodeUniverses(t *testing.T) {
	hash := func(params []string, level, constant string) string {
		t.Helper()
		got, err := CanonicalTypeHash(params, []Node{
			{Kind: "const", Value: constant + " [" + level + "]"},
			{Kind: "sort", Value: level + "+1"},
			{Kind: "app", Args: []int{0, 1}},
		})
		if err != nil {
			t.Fatal(err)
		}
		return got
	}
	want := hash([]string{"u", "v"}, "u", "List")
	for _, name := range []string{"α", "u₁", "α₂", "u'"} {
		t.Run(name, func(t *testing.T) {
			params := []string{name, "v"}
			if hash(params, name, "List") != want {
				t.Error("renaming the first universe changed the hash")
			}
			if hash(params, "v", "List") == want {
				t.Error("different universe positions have the same hash")
			}
			if hash(params, name, "Array") == want {
				t.Error("different constants have the same hash")
			}
		})
	}
	if hash([]string{"u₁", "u₂"}, "u₁", "List") == hash([]string{"u₁", "u₂"}, "u₂", "List") {
		t.Error("distinct subscripted universes have the same hash")
	}
}

func TestQuotedUniverseNames(t *testing.T) {
	hash := func(param, kind, value string) string {
		t.Helper()
		h, err := CanonicalTypeHash([]string{param}, []Node{{Kind: kind, Value: value}})
		if err != nil {
			t.Fatal(err)
		}
		return h
	}
	for _, tt := range []struct {
		name, kind     string
		param1, value1 string
		param2, value2 string
		equal          bool
	}{
		{"different constants", "const", "u", "«foo u» [u]", "v", "«foo v» [v]", false},
		{"same constant", "const", "u", "«foo u» [u]", "v", "«foo u» [v]", true},
		{"quoted universe", "const", "«a b»", "List [«a b»]", "u", "List [u]", true},
		{"brackets in names", "const", "«a [b]»", "Foo.«x [u]» [«a [b]»]", "u", "Foo.«x [u]» [u]", true},
		{"dotted universe", "sort", "Foo.«a b»", "Foo.«a b» + 1", "u", "u + 1", true},
		{"quoted delimiter", "sort", "«u + 1»", "«u + 1»", "u", "u + 1", false},
	} {
		t.Run(tt.name, func(t *testing.T) {
			a := hash(tt.param1, tt.kind, tt.value1)
			b := hash(tt.param2, tt.kind, tt.value2)
			if (a == b) != tt.equal {
				t.Errorf("hashes for %q and %q equal = %t, want %t", tt.value1, tt.value2, a == b, tt.equal)
			}
		})
	}
}
