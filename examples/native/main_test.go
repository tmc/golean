package main

import (
	"context"
	"errors"
	"os"
	"os/exec"
	"strings"
	"testing"
)

func TestMain(m *testing.M) {
	if ServeIsolatedIfRequested() {
		os.Exit(0)
	}
	os.Exit(m.Run())
}

func TestManifestShort(t *testing.T) {
	if GeneratedABIDigest == "" || GeneratedSignatureManifest.Root != "Native" {
		t.Fatalf("unexpected manifest: digest=%q root=%q", GeneratedABIDigest, GeneratedSignatureManifest.Root)
	}
	if err := VerifyLibrary(t.Context(), "/nonexistent/libnative.so", t.TempDir()); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("VerifyLibrary missing = %v, want not-exist", err)
	}
}

func TestIsolatedGuardsShort(t *testing.T) {
	t.Run("recursion_guard", func(t *testing.T) {
		t.Setenv("GOLEAN_ISOLATED_DEPTH", "1")
		_, err := OpenIsolated(t.Context(), "/nonexistent/libnative.so")
		if err == nil || !strings.Contains(err.Error(), "recursive") {
			t.Fatalf("expected recursive spawn error, got %v", err)
		}
	})

	t.Run("non_wired_worker_rejected", func(t *testing.T) {
		t.Setenv("GOLEAN_ISOLATED_DEPTH", "")
		_, err := OpenIsolated(t.Context(), "/nonexistent/libnative.so", WithWorkerCommand(func(ctx context.Context) *exec.Cmd {
			return exec.CommandContext(ctx, "sh", "-c", "echo not-a-worker")
		}))
		if err == nil || !strings.Contains(err.Error(), "handshake") {
			t.Fatalf("expected handshake error, got %v", err)
		}
	})
}

func TestNativeExample(t *testing.T) {
	if os.Getenv("GOLEAN_TEST_NATIVE") == "" && os.Getenv("GOLEAN_TEST_RICH") == "" && os.Getenv("GOLEAN_TEST_HELLO") == "" {
		t.Skip("set GOLEAN_TEST_NATIVE=1 (or GOLEAN_TEST_RICH=1) to run native example")
	}
	if err := run(t.Context()); err != nil {
		t.Fatal(err)
	}
}
