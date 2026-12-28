package proofstate_test

import (
	"fmt"

	"github.com/tmc/golean/exp/proofstate"
)

func ExampleDefaultBudget() {
	b := proofstate.DefaultBudget()
	fmt.Printf("heartbeats=%d recDepth=%d maxStates=%d maxDepth=%d\n",
		b.MaxHeartbeats, b.MaxRecDepth, b.MaxStates, b.MaxDepth)
	// Output:
	// heartbeats=200000000 recDepth=1024 maxStates=4096 maxDepth=128
}
