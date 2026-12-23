package editor_test

import (
	"context"
	"fmt"

	"github.com/tmc/golean/editor"
)

func ExampleOpen() {
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	_, err := editor.Open(ctx, "Example.lean")
	fmt.Println(err != nil)
	// Output: true
}
