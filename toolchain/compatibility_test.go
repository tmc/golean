package toolchain

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestUnprofiledSubprocess(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("ELAN_HOME", dir)
	const pin = "leanprover/lean4:v4.99.2"
	if err := os.WriteFile(filepath.Join(dir, "lean-toolchain"), []byte(pin), 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := Subprocess(t.Context(), dir); err == nil || !strings.Contains(err.Error(), "elan toolchain install "+pin) {
		t.Errorf("missing installation: %v", err)
	}
	bin := filepath.Join(dir, "toolchains", "leanprover--lean4---v4.99.2", "bin")
	if err := os.MkdirAll(bin, 0755); err != nil {
		t.Fatal(err)
	}
	write := func(tool, script string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(bin, tool), []byte("#!/bin/sh\n"+script), 0700); err != nil {
			t.Fatal(err)
		}
	}
	rev := strings.Repeat("1", 40)
	write("lean", "case $1 in --short-version) echo 4.99.2;; --githash) echo "+rev+";; *) exit 1;; esac")
	write("lake", "echo 'Lake (Lean version 4.99.2)'")
	tc, err := Subprocess(t.Context(), dir)
	if err != nil || tc.ReviewedRevision() || tc.Profile.Revision != rev || tc.Profile.Headers != nil {
		t.Fatalf("got %+v, %v", tc, err)
	}
	if _, err := Project(t.Context(), dir); err == nil {
		t.Fatal("accepted a native toolchain without a profile")
	}
	write("lake", "echo 'Lake (Lean version 4.99.1)'")
	if _, err := Subprocess(t.Context(), dir); err == nil {
		t.Fatal("accepted a mismatched Lake")
	}
}
