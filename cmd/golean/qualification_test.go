package main

import (
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestNativeEvents(t *testing.T) {
	want := map[string][]string{"p": {"TestInline", "TestInline/foo"}}
	const pass = `{"Package":"p","Test":"TestInline","Action":"pass"}`
	for _, tt := range []struct {
		name, event string
		ok          bool
	}{
		{"pass", `{"Package":"p","Test":"TestInline/foo","Action":"pass"}`, true},
		{"skip", `{"Package":"p","Test":"TestInline/foo","Action":"skip"}`, false},
		{"missing", "", false},
		{"other package", `{"Package":"q","Test":"TestInline/foo","Action":"pass"}`, false},
		{"output", `{"Package":"p","Action":"output","Output":"--- PASS: TestInline/foo (0.00s)"}`, false},
		{"truncated", "{", false},
	} {
		t.Run(tt.name, func(t *testing.T) {
			err := checkNativeTests(strings.NewReader(pass+"\n"+tt.event), io.Discard, want)
			if (err == nil) != tt.ok {
				t.Fatalf("err = %v", err)
			}
		})
	}
}

func TestRegeneration(t *testing.T) {
	a, b := t.TempDir(), t.TempDir()
	write := func(dir, name, text string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write(a, "handwritten.go", "unrelated")
	write(a, "inline.gen_test.go", "one")
	if compareGenerated(a, b) == nil || compareGenerated(b, a) == nil {
		t.Fatal("accepted file set drift")
	}
	write(b, "inline.gen_test.go", "two")
	if compareGenerated(a, b) == nil {
		t.Fatal("accepted changed test")
	}
	write(b, "inline.gen_test.go", "one")
	if err := compareGenerated(a, b); err != nil {
		t.Fatal(err)
	}
}
