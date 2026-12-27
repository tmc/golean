package environment

import (
	"context"
	"fmt"
	"os"
	"slices"
	"strings"
	"testing"
)

func ExampleLookup() {
	_, err := Lookup(context.Background(), ".", "Hello", "")
	fmt.Println(err)
	// Output: empty declaration name
}
func TestDecode(t *testing.T) {
	for _, out := range []string{"", "query y {}", "query x {}\nquery x {}", "query x {"} {
		if decode([]byte(out), "x", new(Declaration)) == nil {
			t.Fatalf("accepted %q", out)
		}
	}
}
func TestHello(t *testing.T) {
	if os.Getenv("GOLEAN_TEST_HELLO") == "" {
		t.Skip("set GOLEAN_TEST_HELLO after building Hello")
	}
	const dir = "../examples/hello"
	names, err := List(t.Context(), dir, "Hello")
	if err != nil || !slices.Contains(names, "Hello.add_zero") {
		t.Fatal(names, err)
	}
	for _, name := range []string{"Hello.add", "Hello.add_zero"} {
		d, err := Lookup(t.Context(), dir, "Hello", name)
		if err != nil {
			t.Fatal(err)
		}
		if len(d.Body) == 0 || d.Module != "Hello" {
			t.Fatal("missing body", name)
		}
		if name == "Hello.add" && !slices.Contains(d.Users, "Hello.add_zero") {
			t.Fatal(d.Users)
		}
		if name == "Hello.add_zero" && (!slices.Contains(d.TypeUses, "Hello.add") || d.Kind != "theorem") {
			t.Fatal(d.TypeUses)
		}
	}
}

func ExampleSummarize() {
	_, err := Summarize(context.Background(), ".", "Hello", "")
	fmt.Println(err)
	// Output: empty declaration name
}

func TestSummarize(t *testing.T) {
	for _, names := range [][]string{nil, {"Hello.add", ""}} {
		if _, err := Summarize(t.Context(), ".", "Hello", names...); err == nil {
			t.Errorf("accepted %q", names)
		}
	}
}

func ExampleAxiomPrelude() {
	script := AxiomPrelude() + "\n#check GoLean.axioms\n"
	fmt.Println(strings.HasPrefix(script, "import Lean"))
	// Output: true
}
