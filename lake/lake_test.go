package lake

import (
	"context"
	"fmt"
	"github.com/tmc/golean/toolchain"
)

func ExampleCommand() {
	cmd := Command(context.Background(), toolchain.Toolchain{Root: "/opt/lean"}, "project", "build", "Demo")
	fmt.Println(cmd.Dir, cmd.Args[1:])
	// Output: project [build Demo]
}
