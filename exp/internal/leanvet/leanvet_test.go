package leanvet_test

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/tmc/golean/exp/internal/leanvet"
	"github.com/tmc/golean/exp/internal/vet"
)

func writeFiles(t *testing.T, root string, files map[string]string) {
	t.Helper()
	for rel, content := range files {
		full := filepath.Join(root, rel)
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(full, []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}

func hasRule(rep *vet.Report, rule string) bool {
	for _, d := range rep.Diagnostics {
		if d.Rule == rule {
			return true
		}
	}
	return false
}

func TestLeanVetRequiresDenominatorAndExplicitMode(t *testing.T) {
	emptyDir := t.TempDir()
	if _, err := leanvet.Run(context.Background(), leanvet.Options{Root: emptyDir, Fast: true}); err == nil {
		t.Fatal("expected error on empty directory, got nil")
	}

	dir := t.TempDir()
	writeFiles(t, dir, map[string]string{
		"Ok.lean": "theorem ok : 1 = 1 := rfl\n",
	})
	if _, err := leanvet.Run(context.Background(), leanvet.Options{Root: dir, Fast: false}); err == nil {
		t.Fatal("expected error when Modules is empty and Fast is false, got nil")
	}

	rep, err := leanvet.Run(context.Background(), leanvet.Options{Root: dir, Fast: true})
	if err != nil {
		t.Fatalf("unexpected error in explicit fast mode: %v", err)
	}
	if rep.Mode != "fast-preview" {
		t.Fatalf("expected mode=fast-preview, got %q", rep.Mode)
	}
	if rep.Examined.LeanFiles != 1 || rep.Examined.Declarations != 1 {
		t.Fatalf("unexpected examined counts: %+v", rep.Examined)
	}
}

func TestLeanVetBadFixedAndRenamedCases(t *testing.T) {
	tests := []struct {
		name      string
		files     map[string]string
		wantRules []string
		wantZero  bool
	}{
		{
			name: "clean_ignores_comments_strings_and_primed_idents",
			files: map[string]string{
				"Clean.lean": `
-- sorry admit axiom in comment
/- nested /- sorry admit -/ axiom foo -/
def msg : String := "sorry admit axiom"
def q : Char := '"'
theorem ok_thm (x' : Nat) : x' + 0 = x' := by omega
`,
			},
			wantZero: true,
		},
		{
			name: "bad_sorry_after_quote_char_literal",
			files: map[string]string{
				"QuoteSorry.lean": `
def q : Char := '"'
theorem t : 1 = 2 := sorry
`,
			},
			wantRules: []string{"sorry-source"},
		},
		{
			name: "bad_sorry_after_raw_string_backslash",
			files: map[string]string{
				"RawStr.lean": "def s : String := r\"\\\"\ntheorem t : 1 = 2 := sorry\n",
			},
			wantRules: []string{"sorry-source"},
		},
		{
			name: "bad_sorry_after_hash_raw_string",
			files: map[string]string{
				"HashRaw.lean": "def s : String := r#\"\\\"#\ntheorem t : 1 = 2 := sorry\n",
			},
			wantRules: []string{"sorry-source"},
		},
		{
			name: "bad_stop_tactic",
			files: map[string]string{
				"Stop.lean": "theorem base : 1 = 2 := by\n  stop\n  rfl\n",
			},
			wantRules: []string{"sorry-source"},
		},
		{
			name: "clean_identifier_named_stop_not_flagged",
			files: map[string]string{
				"StopIdent.lean": "def stop : Nat := 0\ntheorem ok : stop = 0 := rfl\n",
			},
			wantZero: true,
		},
		{
			name: "bad_by_admit",
			files: map[string]string{
				"Admit.lean": `
theorem t : 1 = 2 := by admit
`,
			},
			wantRules: []string{"sorry-source"},
		},
		{
			name: "bad_admit_renamed_with_attribute",
			files: map[string]string{
				"AdmitAttr.lean": `
@[simp] lemma helper_xyz : 3 = 4 := by
  admit
`,
			},
			wantRules: []string{"sorry-source"},
		},
		{
			name: "bad_custom_axiom",
			files: map[string]string{
				"Ax.lean": "axiom magic : 1 = 2\n",
			},
			wantRules: []string{"custom-axiom-source"},
		},
		{
			name: "bad_attributed_false_hypothesis",
			files: map[string]string{
				"AttrVac.lean": `
@[simp] theorem t (h : False) : 1 = 2 := False.elim h
`,
			},
			wantRules: []string{"vacuous-theorem"},
		},
		{
			name: "bad_contradictory_numeric_equality_hypothesis",
			files: map[string]string{
				"Contra.lean": `
theorem renamed_contra (hyp : 1 = 2) : False := by omega
`,
			},
			wantRules: []string{"vacuous-theorem"},
		},
		{
			name: "bad_vacuous_true_goal",
			files: map[string]string{
				"TrueGoal.lean": `
theorem renamed_trivial : True := trivial
`,
			},
			wantRules: []string{"vacuous-theorem"},
		},
		{
			name: "orphan_checked_cross_file_consumer_not_flagged",
			files: map[string]string{
				"a/Witness.lean": "theorem cross_used : Checked a b c := rfl\n",
				"b/Use.lean":     "theorem prop : ∃ p, Checked a b c ∧ safe p := ⟨_, cross_used, safe_p⟩\n",
			},
			wantZero: true,
		},
		{
			name: "bad_orphan_checked_unreferenced",
			files: map[string]string{
				"Witness.lean": "theorem isolated_witness : Checked a b c := rfl\n",
			},
			wantRules: []string{"orphan-checked"},
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			dir := t.TempDir()
			writeFiles(t, dir, tc.files)
			rep, err := leanvet.Run(context.Background(), leanvet.Options{
				Root: dir,
				Fast: true,
			})
			if err != nil {
				t.Fatalf("Run failed: %v", err)
			}
			if tc.wantZero {
				if rep.Summary.Total != 0 {
					t.Fatalf("expected 0 diagnostics, got %+v", rep.Diagnostics)
				}
				return
			}
			for _, want := range tc.wantRules {
				if !hasRule(rep, want) {
					t.Errorf("expected rule %q in diagnostics, got %+v", want, rep.Diagnostics)
				}
			}
		})
	}
}

func TestLeanVetCLIMissingModAndEmptyDirExit2(t *testing.T) {
	dir := t.TempDir()
	writeFiles(t, dir, map[string]string{"A.lean": "theorem a : 1 = 1 := rfl\n"})
	_, err := leanvet.Run(context.Background(), leanvet.Options{Root: dir})
	if err == nil || !strings.Contains(err.Error(), "-mod") {
		t.Fatalf("expected -mod error, got %v", err)
	}
	rep, err := leanvet.Run(context.Background(), leanvet.Options{Root: dir, Fast: true})
	if err != nil {
		t.Fatalf("unexpected fast error: %v", err)
	}
	if !strings.Contains(rep.FormatSummary(), "preview, no findings") {
		t.Fatalf("expected preview label in fast summary, got %q", rep.FormatSummary())
	}
}

func TestLeanVetFullModeStaleBuildAndUnlistedModule(t *testing.T) {
	tcData, err := os.ReadFile(filepath.Join("..", "..", "..", "examples", "hello", "lean-toolchain"))
	if err != nil {
		t.Skipf("no example lean-toolchain: %v", err)
	}
	dir := t.TempDir()
	writeFiles(t, dir, map[string]string{
		"lean-toolchain": string(tcData),
		"lakefile.toml":  "name = \"t\"\ndefaultTargets = [\"A\", \"B\"]\n\n[[lean_lib]]\nname = \"A\"\n\n[[lean_lib]]\nname = \"B\"\n",
		"A.lean":         "theorem a_ok : 1 = 1 := rfl\n",
		"B.lean":         "theorem b_ok : 2 = 2 := rfl\n",
	})

	// 1. Default full mode with no Modules discovers both [[lean_lib]] A and B,
	// builds them, and inspects both cleanly.
	rep, err := leanvet.Run(context.Background(), leanvet.Options{Root: dir})
	if err != nil {
		t.Fatalf("full auto-discover run failed: %v", err)
	}
	if rep.Examined.LeanModules != 2 || rep.Summary.Total != 0 {
		t.Fatalf("expected 2 modules and 0 findings, got examined=%+v diags=%+v", rep.Examined, rep.Diagnostics)
	}

	// 2. Partial -mod A flags B as uninspected-module [WARNING].
	repPart, err := leanvet.Run(context.Background(), leanvet.Options{
		Root:    dir,
		Modules: []string{"A"},
		NoBuild: true,
	})
	if err != nil {
		t.Fatalf("partial run failed: %v", err)
	}
	if !hasRule(repPart, "uninspected-module") {
		t.Fatalf("expected uninspected-module warning for B, got %+v", repPart.Diagnostics)
	}

	// Explicitly excluding B clears the warning.
	repExcl, err := leanvet.Run(context.Background(), leanvet.Options{
		Root:           dir,
		Modules:        []string{"A"},
		ExcludeModules: []string{"B"},
		NoBuild:        true,
	})
	if err != nil {
		t.Fatalf("excluded run failed: %v", err)
	}
	if repExcl.Summary.Total != 0 {
		t.Fatalf("expected 0 findings when B explicitly excluded, got %+v", repExcl.Diagnostics)
	}

	// 3. Modify A.lean to an unfinished `stop` proof without rebuilding.
	// Wait briefly or bump mtime forward so mtime strictly exceeds .olean mtime.
	aPath := filepath.Join(dir, "A.lean")
	if err := os.WriteFile(aPath, []byte("theorem base : 1 = 2 := by\n  stop\n  rfl\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	oStat, err := os.Stat(filepath.Join(dir, ".lake", "build", "lib", "lean", "A.olean"))
	if err != nil {
		t.Fatalf("stat A.olean: %v", err)
	}
	bump := oStat.ModTime().Add(2e9)
	if err := os.Chtimes(aPath, bump, bump); err != nil {
		t.Fatal(err)
	}

	// Under NoBuild=true, stale .olean MUST error rather than silently pass.
	if _, err := leanvet.Run(context.Background(), leanvet.Options{
		Root:           dir,
		Modules:        []string{"A"},
		ExcludeModules: []string{"B"},
		NoBuild:        true,
	}); err == nil || !strings.Contains(err.Error(), "stale") {
		t.Fatalf("expected stale build error under NoBuild, got %v", err)
	}

	// Under default (NoBuild=false), leanvet rebuilds A and catches sorryAx + stop.
	repRebuild, err := leanvet.Run(context.Background(), leanvet.Options{
		Root:           dir,
		Modules:        []string{"A"},
		ExcludeModules: []string{"B"},
	})
	if err != nil {
		t.Fatalf("rebuild run failed: %v", err)
	}
	if !hasRule(repRebuild, "axioms") || !hasRule(repRebuild, "sorry-source") {
		t.Fatalf("expected axioms (sorryAx) and sorry-source after rebuild, got %+v", repRebuild.Diagnostics)
	}
}
