//go:build unix

package leanprobe

import (
	"context"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/tmc/golean/toolchain"
)

func TestRequire(t *testing.T) {
	t.Setenv("GOLEAN_QUERY_CACHE", "")
	tc := toolchain.Toolchain{Root: t.TempDir(), Profile: toolchain.Profile{Release: "v4.99.2", Revision: strings.Repeat("a", 40)}}
	bin := filepath.Join(tc.Root, "bin")
	if err := os.Mkdir(bin, 0700); err != nil {
		t.Fatal(err)
	}
	write := func(body string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(bin, "lean"), []byte(`#!/bin/sh
test "$1" = --stdin && test "$LEAN_ABORT_ON_PANIC" = 1 || exit 2
`+body), 0700); err != nil {
			t.Fatal(err)
		}
	}
	ctx := t.Context()
	src := []byte("import Lean")
	write("cat")
	if err := Require(ctx, tc, "test", src); err == nil || !strings.Contains(err.Error(), "missing completion marker") {
		t.Fatalf("echoed source: %v", err)
	}
	const success = `sed -n 's/^#eval IO.println "\(.*\)"$/\1/p'`
	write(success + "; echo 'incompatible' >&2; exit 1")
	if err := Require(ctx, tc, "test", src); err == nil || !strings.Contains(err.Error(), "incompatible") {
		t.Fatalf("marker on failure: %v", err)
	}
	write(success)
	if err := Require(ctx, tc, "test", src); err != nil {
		t.Fatal(err)
	}
	write("exit 1")
	if err := Require(ctx, tc, "test", src); err != nil {
		t.Fatalf("cache miss: %v", err)
	}
	canceled, cancel := context.WithCancel(ctx)
	cancel()
	if err := Require(canceled, tc, "test", src); !errors.Is(err, context.Canceled) {
		t.Fatalf("canceled: %v", err)
	}
	if err := Require(ctx, tc, "test", []byte("import Init")); err == nil {
		t.Fatal("reused probe for another worker")
	}
	changed := tc
	changed.Profile.Revision = strings.Repeat("b", 40)
	if err := Require(ctx, changed, "test", src); err == nil {
		t.Fatal("reused probe for another revision")
	}
	t.Setenv("GOLEAN_QUERY_CACHE", "off")
	if err := Require(ctx, tc, "test", src); err == nil {
		t.Fatal("reused disabled cache")
	}
}
