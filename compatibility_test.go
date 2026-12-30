package lean_test

import (
	"context"
	"errors"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/environment"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/proof"
	"github.com/tmc/golean/toolchain"
)

var hex40 = regexp.MustCompile(`^[a-f0-9]{40}$`)

// TestCompatibilityUnprofiledToolchain exercises an installed, unprofiled pinned
// Lean toolchain (for example GOLEAN_TEST_UNPROFILED=v4.34.1) end-to-end across
// subprocess selection, Lake build, data-only environment summaries (including
// a hidden transitive sorry), proof checking/replay, and compiler inspection,
// while verifying that native toolchain.Project still refuses it.
func TestCompatibilityUnprofiledToolchain(t *testing.T) {
	release := strings.TrimSpace(os.Getenv("GOLEAN_TEST_UNPROFILED"))
	if release == "" {
		t.Skip("set GOLEAN_TEST_UNPROFILED=<exact-unprofiled-release> (e.g. v4.34.1)")
	}

	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Minute)
	defer cancel()

	dir := t.TempDir()
	files := map[string]string{
		"lean-toolchain": "leanprover/lean4:" + release + "\n",
		"lakefile.toml":  "name = \"compatprobe\"\n[[lean_lib]]\nname = \"Compat\"\n",
		"Compat.lean": `def helper (n : Nat) : Nat := n + 0

theorem hiddenSorryHelper : False := by sorry

theorem cleanAddZero (n : Nat) : helper n = n := by
  simp [helper]

theorem hiddenSorryThm : False := hiddenSorryHelper

structure Pair where
  x : UInt32
  y : UInt32

@[export compat_sum] def compatSum (p : Pair) : UInt32 := p.x + p.y
`,
	}
	for name, content := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(content), 0o600); err != nil {
			t.Fatalf("write %s: %v", name, err)
		}
	}

	// Native profile selection must still refuse an unprofiled release.
	if tcNat, err := toolchain.Project(ctx, dir); !errors.Is(err, toolchain.ErrNoProfile) {
		t.Fatalf("toolchain.Project(%s) got %+v, %v, want ErrNoProfile", release, tcNat.Profile, err)
	}

	// Subprocess selection must succeed without native headers and record the exact revision.
	tc, err := toolchain.Subprocess(ctx, dir)
	if err != nil {
		t.Fatalf("toolchain.Subprocess(%s): %v", release, err)
	}
	if tc.ReviewedRevision() {
		t.Fatalf("%s already has a reviewed revision", release)
	}
	if tc.Profile.Release != release {
		t.Fatalf("Profile.Release = %q, want %q", tc.Profile.Release, release)
	}
	if tc.Profile.Headers != nil {
		t.Fatalf("Profile.Headers = %v, want nil for unprofiled subprocess toolchain", tc.Profile.Headers)
	}
	if !hex40.MatchString(tc.Profile.Revision) {
		t.Fatalf("Profile.Revision = %q, want 40-char lowercase hex SHA", tc.Profile.Revision)
	}
	rawGithash, err := tc.Command(ctx, "lean", "--githash").Output()
	if err != nil {
		t.Fatalf("lean --githash: %v", err)
	}
	wantRevision := strings.TrimSpace(string(rawGithash))
	if tc.Profile.Revision != wantRevision {
		t.Fatalf("Profile.Revision = %q, want lean --githash %q", tc.Profile.Revision, wantRevision)
	}
	id := tc.Identity()
	if id.Release != release || id.Revision != wantRevision || id.Digest == "" {
		t.Fatalf("Identity = %+v, want release=%q revision=%q non-empty digest", id, release, wantRevision)
	}
	t.Logf("unprofiled toolchain %s revision=%s lake=%q digest=%s", id.Release, id.Revision, id.Lake, id.Digest)

	if err := lake.Check(ctx, tc, dir); err != nil {
		t.Fatalf("lake.Check(%s): %v", release, err)
	}
	buildRes, err := lake.Build(ctx, tc, dir, lake.BuildOptions{QuietStderr: true}, "Compat")
	if err != nil {
		t.Fatalf("lake.Build(%s): %v (stdout=%s stderr=%s)", release, err, buildRes.Stdout, buildRes.Stderr)
	}

	t.Run("environment_Summarize_with_hidden_sorry", func(t *testing.T) {
		rows, err := environment.Summarize(ctx, dir, "Compat", "cleanAddZero", "hiddenSorryThm")
		if err != nil {
			t.Fatalf("environment.Summarize: %v", err)
		}
		if len(rows) != 2 {
			t.Fatalf("Summarize returned %d rows, want 2", len(rows))
		}
		clean, bad := rows[0], rows[1]
		if clean.Name != "cleanAddZero" || slices.Contains(clean.Axioms, "sorryAx") {
			t.Fatalf("unexpected clean summary: %+v", clean)
		}
		if clean.Provenance.Toolchain != id {
			t.Fatalf("clean provenance toolchain = %+v, want %+v", clean.Provenance.Toolchain, id)
		}
		if bad.Name != "hiddenSorryThm" || !slices.Contains(bad.Axioms, "sorryAx") {
			t.Fatalf("expected hiddenSorryThm to report sorryAx, got %+v", bad)
		}
		if bad.Provenance.Toolchain != id {
			t.Fatalf("hiddenSorryThm provenance toolchain = %+v, want %+v", bad.Provenance.Toolchain, id)
		}
	})

	t.Run("proof_Open_check_and_replay", func(t *testing.T) {
		sess, err := proof.Open(ctx, dir, proof.OpenOptions{UseCache: true, Modules: []string{"Compat"}})
		if err != nil {
			t.Fatalf("proof.Open: %v", err)
		}
		defer sess.Close()

		if got := sess.Binding().Toolchain; got != id {
			t.Fatalf("session binding toolchain = %+v, want %+v", got, id)
		}
		root := sess.Root()
		prop, err := root.Elaborate(ctx, "∀ n : Nat, n + 0 = n")
		if err != nil {
			t.Fatalf("Elaborate: %v", err)
		}
		res, err := root.CheckProof(ctx, prop, "simp", proof.CoreAxiomPolicy())
		if err != nil {
			t.Fatalf("CheckProof(simp): %v", err)
		}
		if !res.Proved || slices.Contains(res.Axioms, "sorryAx") || res.Provenance.Toolchain != id {
			t.Fatalf("unexpected ProofResult: %+v", res)
		}

		// Hidden transitive sorry must still be rejected by proof.CheckProof.
		falseProp, err := root.Elaborate(ctx, "False")
		if err != nil {
			t.Fatalf("Elaborate(False): %v", err)
		}
		if _, err := root.CheckProof(ctx, falseProp, "exact hiddenSorryHelper", proof.CoreAxiomPolicy()); !errors.Is(err, proof.ErrHasSorry) {
			t.Fatalf("CheckProof(hiddenSorryHelper) = %v, want ErrHasSorry", err)
		}

		// Real tactic checkpoint + fresh-process + loadExts:=false kernel replay.
		st, err := root.StartGoal(ctx, "∀ n : Nat, n + 0 = n")
		if err != nil {
			t.Fatalf("StartGoal: %v", err)
		}
		step, err := sess.Try(ctx, st.ID, "simp", proof.DefaultBudget())
		if err != nil {
			t.Fatalf("Try(simp): %v", err)
		}
		if !step.OK || step.State == nil || !step.State.Complete {
			t.Fatalf("unexpected Try(simp) result: %+v", step)
		}
		ev, err := sess.VerifyReplay(ctx, step.State.ID, proof.CoreAxiomPolicy())
		if err != nil {
			t.Fatalf("VerifyReplay: %v", err)
		}
		if !ev.Verified || !ev.FreshProcessOK || !ev.KernelChecked || ev.Provenance.Toolchain != id {
			t.Fatalf("unexpected ReplayEvidence: %+v", ev)
		}
	})

	t.Run("compiler_Inspect", func(t *testing.T) {
		rec, err := compiler.Inspect(ctx, tc, dir, "Compat")
		if err != nil {
			t.Fatalf("compiler.Inspect(%s): %v", release, err)
		}
		if rec.Profile.Revision != wantRevision {
			t.Fatalf("Record.Profile.Revision = %q, want %q", rec.Profile.Revision, wantRevision)
		}
		desc, err := rec.Decode()
		if err != nil {
			t.Fatalf("Record.Decode: %v", err)
		}
		if len(desc.Exports) != 1 || desc.Exports[0].Export != "compat_sum" {
			t.Fatalf("unexpected exports: %+v", desc.Exports)
		}
		if len(desc.Types) != 1 || len(desc.Types[0].Ctors) != 1 || len(desc.Types[0].Ctors[0].Fields) != 2 {
			t.Fatalf("unexpected inspected types: %+v", desc.Types)
		}
	})
}
