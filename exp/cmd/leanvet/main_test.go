package main

import (
	"bytes"
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestLeanVetCLI(t *testing.T) {
	// Empty dir -> exit 2.
	empty := t.TempDir()
	var out, errBuf bytes.Buffer
	if code := run(context.Background(), []string{"-fast", "-root", empty}, &out, &errBuf); code != 2 {
		t.Fatalf("expected exit 2 on empty dir, got %d", code)
	}

	// Non-empty dir without -mod and without -fast -> exit 2 (never silently skip axiom check).
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "Ok.lean"), []byte("theorem ok : 1 = 1 := rfl\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	out.Reset()
	errBuf.Reset()
	if code := run(context.Background(), []string{"-root", dir}, &out, &errBuf); code != 2 {
		t.Fatalf("expected exit 2 when -mod and -fast both omitted, got %d (err=%q)", code, errBuf.String())
	}

	// Quote char literal + sorry AND by admit -> exit 1.
	badDir := t.TempDir()
	badSrc := "def q : Char := '\"'\ntheorem t1 : 1 = 2 := sorry\ntheorem t2 : 1 = 2 := by admit\n"
	if err := os.WriteFile(filepath.Join(badDir, "Bad.lean"), []byte(badSrc), 0o644); err != nil {
		t.Fatal(err)
	}
	out.Reset()
	errBuf.Reset()
	code := run(context.Background(), []string{"-fast", "-strict", "-root", badDir}, &out, &errBuf)
	if code != 1 {
		t.Fatalf("expected exit 1 on quote+sorry and by admit, got %d (out=%q err=%q)", code, out.String(), errBuf.String())
	}
	if !strings.Contains(out.String(), "sorry") || !strings.Contains(out.String(), "admit") {
		t.Fatalf("expected both sorry and admit findings, got %q", out.String())
	}
}
