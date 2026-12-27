package main

import (
	"bytes"
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestGoLeanVetCLI(t *testing.T) {
	// Empty dir -> exit 2.
	empty := t.TempDir()
	var out, errBuf bytes.Buffer
	if code := run(context.Background(), []string{"-fast", "-no-leanvet", "-go", empty}, &out, &errBuf); code != 2 {
		t.Fatalf("expected exit 2 on empty dir, got %d", code)
	}

	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "a.go"), []byte(`package main
type parsedInstr struct { guard string }
func parse() parsedInstr { var i parsedInstr; i.guard = "@%p0"; return i }
`), 0o644); err != nil {
		t.Fatal(err)
	}
	out.Reset()
	errBuf.Reset()
	code := run(context.Background(), []string{"-fast", "-strict", "-no-leanvet", "-go", dir}, &out, &errBuf)
	if code != 1 {
		t.Fatalf("expected exit 1 on dropped guard field, got %d (out=%q err=%q)", code, out.String(), errBuf.String())
	}
	if !strings.Contains(out.String(), "dropped-fields") {
		t.Fatalf("expected dropped-fields in stdout, got %q", out.String())
	}
}

func TestIgnoredModule(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "a.go"), []byte("package a"), 0644); err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	if code := run(t.Context(), []string{"-no-leanvet", "-fast=false", "-mod", "Nope", "-go", dir}, &out, &out); code != 2 {
		t.Fatalf("exit %d: %s", code, out.String())
	}
}
