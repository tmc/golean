package proofbench_test

import (
	"context"
	"fmt"

	"github.com/tmc/golean/exp/challenge"
	"github.com/tmc/golean/exp/proofbench"
)

func Example() {
	suite := proofbench.DefaultSuite()
	if err := suite.Validate(); err != nil {
		panic(err)
	}
	cov := suite.Coverage()
	fmt.Printf("schema=%s target=%d active=%d hold=%d train=%d heldout=%d neg=%d\n",
		suite.Schema, cov.Target, cov.Active, cov.Hold,
		cov.TrainActive, cov.HeldoutActive, cov.NegativeControlActive)
	// Output:
	// schema=golean.proofbench/v1 target=100 active=22 hold=78 train=12 heldout=10 neg=6
}

func ExampleVerifierFunc() {
	ctx := context.Background()

	// Dependency-free PBE replay verifier demonstrating the three-way outcome:
	// 1) overbroad midpointNaive refuted with concrete 0x80000000 overflow witness,
	// 2) guarded candidate accepted after kernel check,
	// 3) mutated proof candidate rejected independently.
	verifier := proofbench.VerifierFunc(func(_ context.Context, c proofbench.Candidate) (proofbench.CheckOutcome, error) {
		switch c.Name {
		case "midpointNaive":
			res := proofbench.CheckBitVec32MidpointOverbroad(false)
			if res.Status == challenge.StatusRefuted && res.Witness != nil {
				return proofbench.CheckOutcome{
					Status:   proofbench.CheckStatusRefuted,
					Verified: false,
					Witness: &proofbench.Witness{
						Kind:     res.Witness.Kind,
						Domain:   res.Witness.Domain,
						Inputs:   res.Witness.Inputs,
						Expected: res.Witness.Expected,
						Observed: res.Witness.Observed,
						Detail:   res.Witness.Detail,
					},
				}, nil
			}
		case "binaryDiagramCalc":
			return proofbench.CheckOutcome{
				Status:      proofbench.CheckStatusProved,
				Verified:    true,
				Axioms:      []string{},
				HasSorry:    false,
				ToolVersion: "v4.37.1",
			}, nil
		}
		return proofbench.CheckOutcome{
			Status:      proofbench.CheckStatusRejectedProof,
			Verified:    false,
			Diagnostics: "mutated proof step rejected",
		}, nil
	})

	for _, cand := range []proofbench.Candidate{
		{ID: "pbe-1", Name: "midpointNaive", Statement: "(a + b) / 2 = exactMidpoint a b"},
		{ID: "pbe-2", Name: "binaryDiagramCalc", Statement: "first (decode (support x)) = root x"},
		{ID: "pbe-3", Name: "binaryDiagramMutated", Statement: "first (decode (support x)) = root x"},
	} {
		out, err := verifier.Verify(ctx, cand)
		if err != nil {
			panic(err)
		}
		if out.Witness != nil {
			fmt.Printf("%s: status=%s verified=%t a=%s b=%s expected=%s observed=%s\n",
				cand.Name, out.Status, out.Verified,
				out.Witness.Inputs["a"], out.Witness.Inputs["b"],
				out.Witness.Expected, out.Witness.Observed)
		} else {
			fmt.Printf("%s: status=%s verified=%t axioms=%d sorry=%t\n",
				cand.Name, out.Status, out.Verified, len(out.Axioms), out.HasSorry)
		}
	}
	// Output:
	// midpointNaive: status=refuted verified=false a=0x80000000 b=0x80000000 expected=0x80000000 observed=0x00000000
	// binaryDiagramCalc: status=proved verified=true axioms=0 sorry=false
	// binaryDiagramMutated: status=rejected_proof verified=false axioms=0 sorry=false
}
