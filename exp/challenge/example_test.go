package challenge_test

import (
	"context"
	"fmt"

	"github.com/tmc/golean/exp/challenge"
)

func Example() {
	results := challenge.RunPairedControls(context.Background())
	for _, pair := range results {
		fmt.Printf("%s: passed=%t clean=%s mutation=%s(%s)\n",
			pair.ControlName, pair.Passed, pair.Clean.Status, pair.Mutation.Status, pair.Mutation.FailureClass)
	}
	timeout := challenge.VerifyTimeoutInconclusive(context.Background())
	fmt.Printf("timeout: status=%s class=%s detected=%t\n",
		timeout.Status, timeout.FailureClass, timeout.Detected)
	// Output:
	// missing_premise: passed=true clean=passed mutation=refuted(missing_premise)
	// vacuous_guard: passed=true clean=passed mutation=refuted(vacuous_guard)
	// wrong_mapping: passed=true clean=passed mutation=refuted(wrong_mapping)
	// stale_result: passed=true clean=passed mutation=refuted(stale_result)
	// sorry: passed=true clean=passed mutation=refuted(sorry)
	// distinguishing_suffix: passed=true clean=passed mutation=refuted(distinguishing_suffix)
	// equality_mutation: passed=true clean=passed mutation=refuted(invalid_explanation)
	// timeout: status=inconclusive class=timeout detected=true
}

func ExampleCheckLeftCancel() {
	g := challenge.FiniteFunc{DomainSize: 1, CodomainSize: 2, Map: []int{0}}
	f := challenge.FiniteFunc{DomainSize: 2, CodomainSize: 1, Map: []int{0, 0}}
	res := challenge.CheckLeftCancel(f, g, false)
	fmt.Println(res.Status, res.FailureClass, res.Witness.Domain)
	// Output:
	// refuted missing_premise A=1,B=2,C=1
}

func ExampleCheckPredictiveEquivalence() {
	forkRes := challenge.CheckPredictiveEquivalence(challenge.ForkSystem(), 0, 1, nil)
	hiddenRes := challenge.CheckPredictiveEquivalence(challenge.HiddenSystem(), 0, 1, nil)
	fmt.Println(forkRes.Status, forkRes.Witness.Suffix)
	fmt.Println(hiddenRes.Status)
	// Output:
	// refuted [false false]
	// passed
}
