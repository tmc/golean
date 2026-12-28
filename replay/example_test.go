package replay_test

import (
	"context"
	"fmt"

	"github.com/tmc/golean/replay"
)

func ExampleSourceHash() {
	fmt.Println(len(replay.SourceHash()))
	// Output: 64
}

func ExampleProject_Leanchecker() {
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	p := replay.Project{Dir: "examples/hello"}
	result, err := p.Leanchecker(ctx, p.Dir, "Hello")
	fmt.Println(result.Checker, result.Status, err != nil)
	// Output: leanchecker failed true
}

func ExampleProject_Nanoda() {
	p := replay.Project{Dir: "examples/hello"}
	// An empty list would give no evidence, even if the checker passed.
	var theorems []string
	result, err := p.Nanoda(context.Background(), "Hello", theorems, nil)
	fmt.Println(result.Status, err)
	// Output: failed kernel replay: nanoda requires a root module and theorem names
}
