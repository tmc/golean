package main

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/tmc/golean/exp/internal/leandiff"
	"github.com/tmc/golean/exp/internal/rehearse"
)

func repoRootForTest(t *testing.T) string {
	t.Helper()
	wd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	dir := wd
	for {
		if _, err := os.Stat(filepath.Join(dir, "go.mod")); err == nil {
			if _, err := os.Stat(filepath.Join(dir, "liblean", "surface.json")); err == nil {
				return dir
			}
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			t.Fatalf("could not locate golean repo root from %s", wd)
		}
		dir = parent
	}
}

func TestCLIUsageAndValidation(t *testing.T) {
	repo := repoRootForTest(t)

	tests := []struct {
		name     string
		args     []string
		wantCode int
		wantErr  string
	}{
		{
			name:     "help",
			args:     []string{"-h"},
			wantCode: 0,
			wantErr:  "usage: rehearse",
		},
		{
			name:     "missing_from_and_to",
			args:     []string{"-repo", repo},
			wantCode: 2,
			wantErr:  "both -from and -to",
		},
		{
			name:     "missing_to",
			args:     []string{"-repo", repo, "-from", "v4.36.0"},
			wantCode: 2,
			wantErr:  "both -from and -to",
		},
		{
			name:     "invalid_from_release",
			args:     []string{"-repo", repo, "-from", "v4.36", "-to", "v4.37.1"},
			wantCode: 2,
			wantErr:  "invalid -from release",
		},
		{
			name:     "unexpected_positional_arg",
			args:     []string{"-repo", repo, "-from", "v4.36.0", "-to", "v4.37.1", "extra"},
			wantCode: 2,
			wantErr:  "unexpected positional arguments",
		},
		{
			name:     "unknown_flag",
			args:     []string{"-no-such-flag"},
			wantCode: 2,
		},
		{
			name:     "empty_mod_flag",
			args:     []string{"-repo", repo, "-from", "v4.36.0", "-to", "v4.37.1", "-mod", " , "},
			wantCode: 2,
			wantErr:  "empty module name",
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			var out, errBuf bytes.Buffer
			got := run(context.Background(), tc.args, &out, &errBuf)
			if got != tc.wantCode {
				t.Fatalf("run(%v) = %d, want %d (stdout=%q stderr=%q)", tc.args, got, tc.wantCode, out.String(), errBuf.String())
			}
			if tc.wantErr != "" && !strings.Contains(errBuf.String(), tc.wantErr) {
				t.Fatalf("stderr = %q, want substring %q", errBuf.String(), tc.wantErr)
			}
		})
	}
}

func TestCLIMissingPrerequisitesAndJSON(t *testing.T) {
	repo := repoRootForTest(t)
	fakeElan := t.TempDir()
	t.Setenv("ELAN_HOME", fakeElan)

	baseArgs := []string{
		"-repo", repo,
		"-from", "v4.98.0",
		"-to", "v4.99.0",
		"-skip-sample",
		"-json",
	}

	// Non-strict: missing prerequisites return exit code 2.
	var out1, err1 bytes.Buffer
	code := run(context.Background(), baseArgs, &out1, &err1)
	if code != 2 {
		t.Fatalf("run(non-strict) = %d, want 2 (stderr=%q)", code, err1.String())
	}
	var rep rehearse.Report
	if err := json.Unmarshal(out1.Bytes(), &rep); err != nil {
		t.Fatalf("invalid JSON output: %v\n%s", err, out1.String())
	}
	if rep.Schema != rehearse.Schema {
		t.Fatalf("schema = %q, want %q", rep.Schema, rehearse.Schema)
	}
	if rep.Verdict != rehearse.VerdictIncompletePrerequisites {
		t.Fatalf("verdict = %s, want %s", rep.Verdict, rehearse.VerdictIncompletePrerequisites)
	}
	if rep.Summary.Failed != 0 || rep.Summary.MissingPrerequisite == 0 {
		t.Fatalf("unexpected summary: %+v", rep.Summary)
	}

	// Strict: missing prerequisites return exit code 1.
	var outStrict, errStrict bytes.Buffer
	codeStrict := run(context.Background(), append(append([]string{}, baseArgs...), "-strict"), &outStrict, &errStrict)
	if codeStrict != 1 {
		t.Fatalf("run(strict) = %d, want 1 (stderr=%q)", codeStrict, errStrict.String())
	}

	// Determinism: repeated invocation produces byte-for-byte identical JSON.
	var out2, err2 bytes.Buffer
	if code2 := run(context.Background(), baseArgs, &out2, &err2); code2 != 2 {
		t.Fatalf("second run = %d, want 2", code2)
	}
	if !bytes.Equal(out1.Bytes(), out2.Bytes()) {
		t.Fatalf("JSON output is not deterministic:\n--- 1 ---\n%s\n--- 2 ---\n%s", out1.String(), out2.String())
	}

	// Text mode writes human-readable report to stdout and summary line to stderr.
	var textOut, textErr bytes.Buffer
	textArgs := []string{"-repo", repo, "-from", "v4.98.0", "-to", "v4.99.0", "-skip-sample"}
	if codeText := run(context.Background(), textArgs, &textOut, &textErr); codeText != 2 {
		t.Fatalf("text run = %d, want 2", codeText)
	}
	if !strings.Contains(textOut.String(), "golean rehearse report (schema="+rehearse.Schema) {
		t.Fatalf("unexpected text stdout: %q", textOut.String())
	}
	if !strings.Contains(textErr.String(), "verdict=incomplete_prerequisites") {
		t.Fatalf("unexpected text stderr summary: %q", textErr.String())
	}
}

func TestCLIUntrustedExternalSampleRefused(t *testing.T) {
	repo := repoRootForTest(t)
	t.Setenv("ELAN_HOME", t.TempDir())

	extSample := t.TempDir()
	if err := os.WriteFile(filepath.Join(extSample, "lakefile.toml"), []byte("name = \"ext\"\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(extSample, "lean-toolchain"), []byte("leanprover/lean4:v4.36.0\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	var out, errBuf bytes.Buffer
	code := run(context.Background(), []string{
		"-repo", repo,
		"-from", "v4.98.0",
		"-to", "v4.99.0",
		"-sample", extSample,
		"-mod", "ExtA,ExtB",
		"-mod", "ExtC",
		"-skip-native",
		"-json",
	}, &out, &errBuf)
	if code != 2 {
		t.Fatalf("run = %d, want 2 (stderr=%q)", code, errBuf.String())
	}

	var rep rehearse.Report
	if err := json.Unmarshal(out.Bytes(), &rep); err != nil {
		t.Fatalf("unmarshal JSON: %v", err)
	}
	if rep.Sample == nil || rep.Sample.Trusted {
		t.Fatalf("expected untrusted sample refusal, got %+v", rep.Sample)
	}
	if !strings.Contains(rep.Sample.TrustReason, "-trust-sample") {
		t.Fatalf("unexpected trustReason: %q", rep.Sample.TrustReason)
	}
	if _, err := os.Stat(filepath.Join(extSample, ".lake")); !os.IsNotExist(err) {
		t.Fatal("external sample must not be built without -trust-sample")
	}
}

func TestCLIIncompleteCoverageVerdictAndExitCode(t *testing.T) {
	cases := []struct {
		name string
		diff *leandiff.Report
	}{
		{
			name: "missing_axioms",
			diff: &leandiff.Report{
				Complete:            false,
				Status:              leandiff.StatusIncomplete,
				UnavailableEvidence: []string{"axioms"},
				Summary:             leandiff.Summary{ComparedCount: 1, Categories: map[leandiff.Category]int{leandiff.CategoryUnknownCoverage: 1}},
				Declarations: []leandiff.DeclDiff{{
					Module:              "Local",
					Name:                "Local.claim",
					Categories:          []leandiff.Category{leandiff.CategoryUnknownCoverage},
					UnavailableEvidence: []string{"axioms"},
				}},
			},
		},
		{
			name: "missing_body",
			diff: &leandiff.Report{
				Complete:            false,
				Status:              leandiff.StatusIncomplete,
				UnavailableEvidence: []string{"body"},
				Summary:             leandiff.Summary{ComparedCount: 1, Categories: map[leandiff.Category]int{leandiff.CategoryUnknownCoverage: 1}},
				Declarations: []leandiff.DeclDiff{{
					Module:              "Local",
					Name:                "Local.claim",
					Categories:          []leandiff.Category{leandiff.CategoryUnknownCoverage},
					UnavailableEvidence: []string{"body"},
				}},
			},
		},
		{
			name: "unresolved_local_helper",
			diff: &leandiff.Report{
				Complete:            false,
				Status:              leandiff.StatusIncomplete,
				UnavailableEvidence: []string{"external_dependencies"},
				Summary:             leandiff.Summary{ComparedCount: 1, Categories: map[leandiff.Category]int{leandiff.CategoryUnknownCoverage: 1}},
				Declarations: []leandiff.DeclDiff{{
					Module:              "Local",
					Name:                "Local.claim",
					Categories:          []leandiff.Category{leandiff.CategoryUnknownCoverage},
					UnavailableEvidence: []string{"external_dependencies"},
					UnverifiedDeps:      []string{"Local.helper"},
				}},
			},
		},
		{
			name: "unattributed_init_foo",
			diff: &leandiff.Report{
				Complete:            false,
				Status:              leandiff.StatusIncomplete,
				UnavailableEvidence: []string{"external_dependencies"},
				Summary:             leandiff.Summary{ComparedCount: 1, Categories: map[leandiff.Category]int{leandiff.CategoryUnknownCoverage: 1}},
				Declarations: []leandiff.DeclDiff{{
					Module:              "Local",
					Name:                "Local.claim",
					Categories:          []leandiff.Category{leandiff.CategoryUnknownCoverage},
					UnavailableEvidence: []string{"external_dependencies"},
					UnverifiedDeps:      []string{"Init.foo"},
				}},
			},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			stubRun := func(context.Context, rehearse.Options) (*rehearse.Report, error) {
				declComp := rehearse.ClassifyDeclDiff(tc.diff, nil, nil)
				rep := &rehearse.Report{
					From: "v4.36.0",
					To:   "v4.37.1",
					Phases: []rehearse.PhaseReport{{
						ID:   "declaration_diff",
						Name: "Declaration Diff (leandiff)",
						Checks: []rehearse.Check{{
							Name:    "leandiff_compare",
							Status:  declComp.Status,
							Summary: "synthetic coverage test",
						}},
					}},
					DeclDiff: &declComp,
				}
				rehearse.FinalizeReport(rep)
				return rep, nil
			}

			// Strict JSON mode must exit 1 and report verdict=incomplete_coverage.
			var jsonOut, jsonErr bytes.Buffer
			codeStrict := runWith(context.Background(), []string{"-from", "v4.36.0", "-to", "v4.37.1", "-strict", "-json"}, &jsonOut, &jsonErr, stubRun)
			if codeStrict != 1 {
				t.Fatalf("strict JSON exit code = %d, want 1 (stderr=%q)", codeStrict, jsonErr.String())
			}
			var got rehearse.Report
			if err := json.Unmarshal(jsonOut.Bytes(), &got); err != nil {
				t.Fatalf("invalid JSON: %v\n%s", err, jsonOut.String())
			}
			if got.Verdict != rehearse.VerdictIncompleteCoverage {
				t.Fatalf("verdict = %s, want %s", got.Verdict, rehearse.VerdictIncompleteCoverage)
			}
			if got.Summary.Incomplete != 1 || got.DeclDiff == nil || got.DeclDiff.Status != rehearse.StatusIncomplete {
				t.Fatalf("unexpected incomplete summary/declDiff: summary=%+v declDiff=%+v", got.Summary, got.DeclDiff)
			}

			// Non-strict JSON mode must also exit nonzero (2).
			var nonStrictOut, nonStrictErr bytes.Buffer
			codeNonStrict := runWith(context.Background(), []string{"-from", "v4.36.0", "-to", "v4.37.1", "-json"}, &nonStrictOut, &nonStrictErr, stubRun)
			if codeNonStrict != 2 {
				t.Fatalf("non-strict JSON exit code = %d, want 2", codeNonStrict)
			}

			// Strict text mode must exit 1 and display incomplete_coverage + incomplete=1.
			var textOut, textErr bytes.Buffer
			codeText := runWith(context.Background(), []string{"-from", "v4.36.0", "-to", "v4.37.1", "-strict"}, &textOut, &textErr, stubRun)
			if codeText != 1 {
				t.Fatalf("strict text exit code = %d, want 1", codeText)
			}
			if !strings.Contains(textOut.String(), "verdict=incomplete_coverage") || !strings.Contains(textOut.String(), "incomplete=1") {
				t.Fatalf("unexpected text output:\n%s", textOut.String())
			}
			if !strings.Contains(textErr.String(), "verdict=incomplete_coverage") || !strings.Contains(textErr.String(), "incomplete=1") {
				t.Fatalf("unexpected stderr summary: %q", textErr.String())
			}
		})
	}

	t.Run("verified_stdlib_exclusion_exits_0_with_disclosure", func(t *testing.T) {
		stubRun := func(context.Context, rehearse.Options) (*rehearse.Report, error) {
			diff := &leandiff.Report{
				Complete:            false,
				Status:              leandiff.StatusIncomplete,
				UnavailableEvidence: []string{"external_dependencies"},
				Summary:             leandiff.Summary{ComparedCount: 1, Categories: map[leandiff.Category]int{leandiff.CategoryUnknownCoverage: 1}},
				Declarations: []leandiff.DeclDiff{{
					Module:              "Local",
					Name:                "Local.claim",
					Categories:          []leandiff.Category{leandiff.CategoryUnknownCoverage},
					UnavailableEvidence: []string{"external_dependencies"},
					UnverifiedDeps:      []string{"Init.Data.Nat.Basic"},
				}},
			}
			origin := &rehearse.StdlibOriginEvidence{
				FromLibRoot:       "/toolchains/v4.36.0/lib/lean",
				ToLibRoot:         "/toolchains/v4.37.1/lib/lean",
				FromSymbolModules: map[string]string{"Init.Data.Nat.Basic": "Init.Data.Nat.Basic"},
				ToSymbolModules:   map[string]string{"Init.Data.Nat.Basic": "Init.Data.Nat.Basic"},
				VerifiedModules: map[string]rehearse.StdlibModuleOrigin{
					"Init.Data.Nat.Basic": {
						Module:    "Init.Data.Nat.Basic",
						FromOlean: "/toolchains/v4.36.0/lib/lean/Init/Data/Nat/Basic.olean",
						ToOlean:   "/toolchains/v4.37.1/lib/lean/Init/Data/Nat/Basic.olean",
					},
				},
			}
			declComp := rehearse.ClassifyDeclDiffWithOrigin(diff, nil, nil, origin)
			rep := &rehearse.Report{
				From: "v4.36.0",
				To:   "v4.37.1",
				Phases: []rehearse.PhaseReport{{
					ID:   "declaration_diff",
					Name: "Declaration Diff (leandiff)",
					Checks: []rehearse.Check{{
						Name:    "leandiff_compare",
						Status:  declComp.Status,
						Summary: "verified stdlib exclusion",
					}},
				}},
				DeclDiff:    &declComp,
				Disclosures: declComp.Disclosures,
			}
			rehearse.FinalizeReport(rep)
			return rep, nil
		}

		var jsonOut, jsonErr bytes.Buffer
		if code := runWith(context.Background(), []string{"-from", "v4.36.0", "-to", "v4.37.1", "-strict", "-json"}, &jsonOut, &jsonErr, stubRun); code != 0 {
			t.Fatalf("strict JSON exit code = %d, want 0 (stderr=%q)", code, jsonErr.String())
		}
		var got rehearse.Report
		if err := json.Unmarshal(jsonOut.Bytes(), &got); err != nil {
			t.Fatalf("invalid JSON: %v", err)
		}
		if got.Verdict != rehearse.VerdictPassedWithExpectedChanges || got.Summary.Incomplete != 0 || len(got.Disclosures) == 0 {
			t.Fatalf("unexpected report: verdict=%s summary=%+v disclosures=%v", got.Verdict, got.Summary, got.Disclosures)
		}

		var textOut, textErr bytes.Buffer
		if code := runWith(context.Background(), []string{"-from", "v4.36.0", "-to", "v4.37.1", "-strict"}, &textOut, &textErr, stubRun); code != 0 {
			t.Fatalf("strict text exit code = %d, want 0", code)
		}
		if !strings.Contains(textOut.String(), "disclosures:") || !strings.Contains(textOut.String(), "Init.Data.Nat.Basic") {
			t.Fatalf("expected disclosures section in text output:\n%s", textOut.String())
		}
	})
}
