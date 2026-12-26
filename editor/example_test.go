package editor_test

import (
	"context"
	"fmt"
	"os/exec"

	"github.com/tmc/golean/editor"
)

func ExampleOpen() {
	ctx, cancel := context.WithCancel(context.Background())
	cancel()
	_, err := editor.Open(ctx, "Example.lean")
	fmt.Println(err != nil)
	// Output: true
}

func ExampleOpenCommand() {
	cmd := exec.Command("lake", "serve")
	// An explicit project directory is required.
	_, err := editor.OpenCommand("Example.lean", cmd)
	fmt.Println(err)
	// Output: missing server command or project directory
}
