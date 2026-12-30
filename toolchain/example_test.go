package toolchain_test

import (
	"context"
	"fmt"
	"log"
	"path/filepath"

	"github.com/tmc/golean/toolchain"
)

func ExampleToolchain_Command() {
	t := toolchain.Toolchain{Root: "/opt/lean"}
	cmd := t.Command(context.Background(), "lean", "--version")
	fmt.Println(filepath.Base(cmd.Path), cmd.Args[1])
	// Output: lean --version
}

func ExampleProject() {
	t, err := toolchain.Project(context.Background(), ".")
	if err != nil {
		log.Fatal(err)
	}
	fmt.Println(t.Profile.Release)
}

func ExampleInspect() {
	_, err := toolchain.Inspect(context.Background(), "nightly")
	fmt.Println(err)
	// Output: expected an exact Lean 4 release, got "nightly"
}

func ExampleSubprocess() {
	_, err := toolchain.Subprocess(context.Background(), "testdata/nightly")
	fmt.Println(err)
	// Output: invalid release "nightly"
}

func ExampleToolchain_ToolPath() {
	t := toolchain.Toolchain{Root: "/opt/lean"}
	_, err := t.ToolPath("../lean")
	fmt.Println(err)
	// Output: invalid toolchain command "../lean"
}

func ExampleToolchain_ReviewedRevision() {
	t := toolchain.Toolchain{Profile: toolchain.Profile{Release: "v4.34.0", Revision: "293d5d0c0c3f3dded4688b3ccd6a33939ac5102b"}}
	fmt.Println(t.ReviewedRevision())
	// Output: true
}
