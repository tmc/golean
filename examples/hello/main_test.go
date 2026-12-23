package main

import (
	"os"
	"testing"
)

func TestHello(t *testing.T) {
	if os.Getenv("GOLEAN_TEST_HELLO") == "" {
		t.Skip("set GOLEAN_TEST_HELLO to run Lean")
	}
	b, err := build(t.Context())
	if err != nil {
		t.Fatal(err)
	}
	if n, err := b.Add(^uint64(0), 2); err != nil || n != 1 {
		t.Fatal(n, err)
	}
	for _, n := range []uint32{0, 1, 2, 3, ^uint32(0)} {
		if ok, err := b.Even(n); err != nil || ok != (n%2 == 0) {
			t.Fatal(n, ok, err)
		}
	}
	for _, s := range []string{"", "Go", "λ\x00世界"} {
		if got, err := b.Greet(s); err != nil || got != "Hello, "+s+"!" {
			t.Fatal(got, err)
		}
	}
	for range 500 {
		if _, err := b.Join("owned", "\xff"); err == nil {
			t.Fatal("accepted invalid UTF-8")
		}
		if got, err := b.Join("λ", "Go"); err != nil || got != "λGo" {
			t.Fatal(got, err)
		}
	}
}
