package lean_test

import (
	"fmt"

	"github.com/tmc/golean"
)

func ExampleBox() {
	o := lean.Box(42)
	fmt.Println(lean.IsScalar(o), lean.Unbox(o))
	// Output: true 42
}

func ExampleTag() {
	// The tag of a boxed scalar is its value: Bool.true is constructor 1.
	fmt.Println(lean.Tag(lean.Box(1)))
	// Output: 1
}
