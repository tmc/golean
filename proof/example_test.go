package proof_test

import (
	"context"
	"errors"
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

func ExampleEnv_CheckProofs() {
	// A released or uninitialized environment cannot return partial results.
	var env proof.Env
	checks, err := env.CheckProofs(context.Background(), []proof.ProofRequest{{Proof: "trivial"}}, proof.CoreAxiomPolicy())
	fmt.Println(checks == nil, errors.Is(err, proof.ErrStaleHandle))
	// Output: true true
}

func ExampleSession_Prove() {
	ctx := context.Background()
	session, err := proof.Open(ctx, ".", proof.OpenOptions{UseCache: true})
	if err != nil {
		panic(err)
	}
	defer session.Close()
	evidence, err := session.Prove(ctx, "∀ n : Nat, n + 0 = n", "simp", proof.CoreAxiomPolicy())
	if err != nil {
		panic(err)
	}
	fmt.Println(evidence.Verified)
}
