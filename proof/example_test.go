package proof_test

import (
	"fmt"

	"github.com/tmc/golean/proof"
)

func ExampleCoreAxiomPolicy() {
	p := proof.CoreAxiomPolicy()
	fmt.Println(p.Check([]string{"propext", "Classical.choice"}) == nil)
	fmt.Println(p.Disallowed([]string{"propext", "sorryAx", "Custom.ax"}))
	// Output:
	// true
	// [Custom.ax sorryAx]
}

func ExampleClassifyAxiom() {
	fmt.Println(proof.ClassifyAxiom("propext"))
	fmt.Println(proof.ClassifyAxiom("sorryAx"))
	fmt.Println(proof.ClassifyAxiom("Lean.ofReduceBool"))
	fmt.Println(proof.ClassifyAxiom("Demo.custom"))
	// Output:
	// core
	// sorry
	// compiler
	// custom
}
