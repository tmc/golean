package compiler

import (
	"fmt"
	"testing"
)

func TestDescription(t *testing.T) {
	for _, tt := range []struct {
		name, out string
		ok        bool
	}{
		{"ok", "message\nlean2go x {}\n", true},
		{"nonce", "lean2go y {}", false},
		{"duplicate", "lean2go x {}\nlean2go x {}", false},
		{"malformed", "lean2go x {", false},
		{"null", "lean2go x null", false},
	} {
		t.Run(tt.name, func(t *testing.T) {
			_, err := description(tt.out, "x")
			if (err == nil) != tt.ok {
				t.Fatalf("description error = %v", err)
			}
		})
	}
}

func ExampleDriverHash() {
	fmt.Println(len(DriverHash()))
	// Output: 32
}

func ExampleInspectorHash() {
	fmt.Println(len(InspectorHash()))
	// Output: 32
}

func ExampleTranslationDriver() {
	fmt.Println(len(TranslationDriver()) > 0)
	// Output: true
}
