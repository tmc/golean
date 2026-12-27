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
