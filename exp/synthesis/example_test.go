package synthesis_test

import (
	"context"
	"fmt"
	"io"

	"github.com/tmc/golean/exp/synthesis"
)

func ExampleExport() {
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	err := synthesis.Export(ctx, ".", synthesis.Options{}, io.Discard)
	fmt.Println(err != nil)
	// Output: true
}

func ExampleOpen() {
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	_, err := synthesis.Open(ctx, ".", []string{"Demo"})
	fmt.Println(err != nil)
	// Output: true
}

func ExampleCheck() {
	goal := synthesis.Expr{{Kind: "const", Name: []synthesis.Component{{Text: "True"}}}}
	_, _, err := synthesis.Check(context.Background(), ".", nil, []synthesis.Candidate{{Statement: goal}})
	fmt.Println(err)
	// Output: expected at least one module
}
