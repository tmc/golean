package search_test

import (
	"fmt"

	"github.com/tmc/golean/exp/internal/leanindex"
	"github.com/tmc/golean/exp/search"
)

func ExampleParseTypeShape() {
	shape := search.ParseTypeShape("∀ (a b : Nat), a + b = b + a")
	fmt.Printf("result=%s head=%s arity=%d args=%v consts=%v\n",
		shape.ResultHead, shape.HeadConst, shape.Arity, shape.ArgHeads, shape.TypeConsts)
	// Output:
	// result=Eq head=HAdd.hAdd arity=2 args=[Nat Nat] consts=[Eq HAdd.hAdd Nat]
}

func Example() {
	lidx := &leanindex.Index{
		Modules: []string{"Arith", "Extra"},
		Declarations: map[string]leanindex.Record{
			"add_comm_wrap": {
				Module:   "Arith",
				Kind:     "theorem",
				Type:     "∀ (a b : Nat), a + b = b + a",
				Axioms:   []string{},
				TypeUses: []string{"Eq", "HAdd.hAdd", "Nat"},
			},
			"mul_zero_wrap": {
				Module:   "Arith",
				Kind:     "theorem",
				Type:     "∀ (a : Nat), a * 0 = 0",
				Axioms:   []string{},
				TypeUses: []string{"Eq", "HMul.hMul", "Nat"},
			},
			"target_thm": {
				Module:   "Arith",
				Kind:     "theorem",
				Type:     "∀ (a b : Nat), a + b = b + a",
				Axioms:   []string{},
				TypeUses: []string{"Eq", "HAdd.hAdd", "Nat"},
			},
		},
	}

	idx := search.Build(lidx, nil).ExcludeTargets("target_thm")
	hits := idx.Search(search.Query{
		GoalTarget:      "∀ (x y : Nat), x + y = y + x",
		ImportedModules: []string{"Arith"},
		Mode:            search.ModeStructural,
		Limit:           2,
	})
	for _, h := range hits {
		fmt.Printf("%s (%s) missing_import=%t\n", h.Name, h.ResultHead, h.MissingImport)
	}
	// Output:
	// add_comm_wrap (Eq) missing_import=false
	// mul_zero_wrap (Eq) missing_import=false
}

func ExampleIndex_Search() {
	lidx := &leanindex.Index{
		Modules: []string{"Base", "Extra"},
		Declarations: map[string]leanindex.Record{
			"extra_bitvec_add_zero": {
				Module:   "Extra",
				Kind:     "theorem",
				Type:     "∀ (x : BitVec 8), x + 0#8 = x",
				Axioms:   []string{},
				TypeUses: []string{"BitVec", "Eq", "HAdd.hAdd"},
			},
		},
	}
	idx := search.Build(lidx, nil)
	hits := idx.Search(search.Query{
		GoalTarget:      "∀ (v : BitVec 8), v + 0#8 = v",
		ImportedModules: []string{"Base"},
		Mode:            search.ModeStructural,
	})
	fmt.Printf("%s missing=%t note=%s\n", hits[0].Name, hits[0].MissingImport, hits[0].ImportNote)
	// Output:
	// extra_bitvec_add_zero missing=true note=add `import Extra` (not imported by current scope)
}
