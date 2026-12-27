package main

import (
	"bytes"
	"context"
	"encoding/json"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/tmc/golean/exp/internal/leandiff"
)

func writeJSONFile(t *testing.T, dir, name string, v any) string {
	t.Helper()
	b, err := json.MarshalIndent(v, "", "  ")
	if err != nil {
		t.Fatal(err)
	}
	p := filepath.Join(dir, name)
	if err := os.WriteFile(p, b, 0o644); err != nil {
		t.Fatal(err)
	}
	return p
}

func fullCaps() leandiff.Capabilities {
	return leandiff.Capabilities{
		HasKind:         true,
		HasTypeText:     true,
		HasTypeHashes:   true,
		HasTypeExpr:     true,
		HasBody:         true,
		HasDependencies: true,
		HasAxioms:       true,
		HasTrustFlags:   true,
		HasProvenance:   true,
	}
}

func completeSnap(records ...leandiff.Record) *leandiff.Snapshot {
	return &leandiff.Snapshot{
		Schema:       leandiff.SnapshotSchema,
		Format:       leandiff.FormatSnapshot,
		Capabilities: fullCaps(),
		Records:      records,
	}
}

func TestCLIUsageAndErrors(t *testing.T) {
	dir := t.TempDir()
	badFile := filepath.Join(dir, "bad.json")
	if err := os.WriteFile(badFile, []byte("{not json"), 0o644); err != nil {
		t.Fatal(err)
	}
	goodFile := writeJSONFile(t, dir, "good.json", completeSnap())

	tests := []struct {
		name     string
		args     []string
		wantCode int
	}{
		{name: "help", args: []string{"-h"}, wantCode: 0},
		{name: "snapshot_help", args: []string{"snapshot", "-h"}, wantCode: 0},
		{name: "no_args", args: nil, wantCode: 2},
		{name: "one_arg", args: []string{goodFile}, wantCode: 2},
		{name: "three_args", args: []string{goodFile, goodFile, goodFile}, wantCode: 2},
		{name: "unknown_flag", args: []string{"-no-such-flag", goodFile, goodFile}, wantCode: 2},
		{name: "missing_before", args: []string{filepath.Join(dir, "missing.json"), goodFile}, wantCode: 2},
		{name: "missing_after", args: []string{goodFile, filepath.Join(dir, "missing.json")}, wantCode: 2},
		{name: "malformed_before", args: []string{badFile, goodFile}, wantCode: 2},
		{name: "malformed_after", args: []string{goodFile, badFile}, wantCode: 2},
		{name: "snapshot_missing_args", args: []string{"snapshot", dir}, wantCode: 2},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			var out, errBuf bytes.Buffer
			got := run(context.Background(), tc.args, &out, &errBuf)
			if got != tc.wantCode {
				t.Fatalf("run(%v) = %d, want %d (stdout=%q stderr=%q)", tc.args, got, tc.wantCode, out.String(), errBuf.String())
			}
		})
	}
}

func TestCLIExitCodesAndFormats(t *testing.T) {
	dir := t.TempDir()

	baseDef := leandiff.Record{
		Module: "M", Name: "M.f", Kind: "def", Type: "Nat → Nat",
		CanonicalTypeHash: "cf", ExactTypeHash: "ef",
		CanonicalBodyHash: "bf1", ExactBodyHash: "ebf1",
		TypeUses: []string{}, BodyUses: []string{}, Axioms: []string{},
	}
	baseThm := leandiff.Record{
		Module: "M", Name: "M.t", Kind: "theorem", Type: "∀ x, M.f x = M.f x",
		CanonicalTypeHash: "ct", ExactTypeHash: "et",
		CanonicalBodyHash: "bt", ExactBodyHash: "ebt",
		TypeUses: []string{"M.f"}, BodyUses: []string{}, Axioms: []string{},
	}

	t.Run("complete_unchanged_exit_0", func(t *testing.T) {
		p1 := writeJSONFile(t, dir, "unchanged1.json", completeSnap(baseDef, baseThm))
		p2 := writeJSONFile(t, dir, "unchanged2.json", completeSnap(baseDef, baseThm))

		var out, errBuf bytes.Buffer
		if code := run(context.Background(), []string{"-strict", p1, p2}, &out, &errBuf); code != 0 {
			t.Fatalf("exit = %d, want 0 (out=%q err=%q)", code, out.String(), errBuf.String())
		}
		if !strings.Contains(out.String(), "status=complete complete=true") {
			t.Errorf("stdout missing complete header:\n%s", out.String())
		}
		if !strings.Contains(errBuf.String(), "verified_unchanged=2") {
			t.Errorf("stderr summary missing verified_unchanged=2: %q", errBuf.String())
		}
	})

	t.Run("changed_def_behind_theorem_exit_1_and_json", func(t *testing.T) {
		afterDef := baseDef
		afterDef.CanonicalBodyHash = "bf2"
		afterDef.ExactBodyHash = "ebf2"
		p1 := writeJSONFile(t, dir, "def_b.json", completeSnap(baseDef, baseThm))
		p2 := writeJSONFile(t, dir, "def_a.json", completeSnap(afterDef, baseThm))

		var out, errBuf bytes.Buffer
		if code := run(context.Background(), []string{"-json", p1, p2}, &out, &errBuf); code != 1 {
			t.Fatalf("exit = %d, want 1 (out=%q err=%q)", code, out.String(), errBuf.String())
		}
		if errBuf.Len() != 0 {
			t.Errorf("expected empty stderr on -json, got %q", errBuf.String())
		}
		var rep leandiff.Report
		if err := json.Unmarshal(out.Bytes(), &rep); err != nil {
			t.Fatalf("invalid JSON output: %v\n%s", err, out.String())
		}
		if rep.Schema != leandiff.ReportSchema {
			t.Errorf("schema = %q, want %q", rep.Schema, leandiff.ReportSchema)
		}
		if rep.Summary.Categories[leandiff.CategoryChangedDefinitionBehindTheorem] != 1 {
			t.Errorf("changed_definition_behind_theorem = %d, want 1", rep.Summary.Categories[leandiff.CategoryChangedDefinitionBehindTheorem])
		}
	})

	t.Run("alpha_change_exit_0_normal_exit_1_strict", func(t *testing.T) {
		afterThm := baseThm
		afterThm.Type = "∀ y, M.f y = M.f y"
		afterThm.ExactTypeHash = "et-alpha"
		p1 := writeJSONFile(t, dir, "alpha_b.json", completeSnap(baseDef, baseThm))
		p2 := writeJSONFile(t, dir, "alpha_a.json", completeSnap(baseDef, afterThm))

		var out, errBuf bytes.Buffer
		if code := run(context.Background(), []string{p1, p2}, &out, &errBuf); code != 0 {
			t.Fatalf("normal exit = %d, want 0 (err=%q)", code, errBuf.String())
		}
		out.Reset()
		errBuf.Reset()
		if code := run(context.Background(), []string{"-strict", p1, p2}, &out, &errBuf); code != 1 {
			t.Fatalf("strict exit = %d, want 1 (err=%q)", code, errBuf.String())
		}
	})

	t.Run("deterministic_output_on_shuffled_inputs", func(t *testing.T) {
		recsBefore := []leandiff.Record{
			baseDef,
			baseThm,
			{
				Module: "A", Name: "A.p", Kind: "theorem", Type: "Alias → Prop",
				CanonicalTypeHash: "cp", ExactTypeHash: "ep",
				CanonicalBodyHash: "bp", ExactBodyHash: "ebp",
				TypeUses: []string{}, BodyUses: []string{}, Axioms: []string{},
			},
		}
		afterDef := baseDef
		afterDef.CanonicalBodyHash = "bf2"
		afterDef.ExactBodyHash = "ebf2"
		recsAfter := []leandiff.Record{
			afterDef,
			baseThm,
			{
				Module: "A", Name: "A.p", Kind: "theorem", Type: "Expanded → Prop",
				CanonicalTypeHash: "cp", ExactTypeHash: "ep",
				CanonicalBodyHash: "bp", ExactBodyHash: "ebp",
				TypeUses: []string{}, BodyUses: []string{}, Axioms: []string{},
			},
		}

		// Use identical Source strings inside the snapshot envelopes so JSON
		// before.source / after.source fields match regardless of temp filename.
		makeNamed := func(src string, recs []leandiff.Record) *leandiff.Snapshot {
			s := completeSnap(recs...)
			s.Source = src
			return s
		}

		p1 := writeJSONFile(t, dir, "ord_b.json", makeNamed("before.snap", recsBefore))
		p2 := writeJSONFile(t, dir, "ord_a.json", makeNamed("after.snap", recsAfter))

		var wantJSON, wantText, errBuf bytes.Buffer
		if code := run(context.Background(), []string{"-json", p1, p2}, &wantJSON, &errBuf); code != 1 {
			t.Fatalf("exit = %d, want 1", code)
		}
		errBuf.Reset()
		if code := run(context.Background(), []string{p1, p2}, &wantText, &errBuf); code != 1 {
			t.Fatalf("exit = %d, want 1", code)
		}

		rng := rand.New(rand.NewPCG(42, 99))
		shufB := slices.Clone(recsBefore)
		shufA := slices.Clone(recsAfter)
		rng.Shuffle(len(shufB), func(i, j int) { shufB[i], shufB[j] = shufB[j], shufB[i] })
		rng.Shuffle(len(shufA), func(i, j int) { shufA[i], shufA[j] = shufA[j], shufA[i] })

		sp1 := writeJSONFile(t, dir, "shuf_b.json", makeNamed("before.snap", shufB))
		sp2 := writeJSONFile(t, dir, "shuf_a.json", makeNamed("after.snap", shufA))

		var gotJSON, gotText bytes.Buffer
		errBuf.Reset()
		if code := run(context.Background(), []string{"-json", sp1, sp2}, &gotJSON, &errBuf); code != 1 {
			t.Fatalf("shuffled json exit = %d, want 1", code)
		}
		errBuf.Reset()
		if code := run(context.Background(), []string{sp1, sp2}, &gotText, &errBuf); code != 1 {
			t.Fatalf("shuffled text exit = %d, want 1", code)
		}

		if !bytes.Equal(gotJSON.Bytes(), wantJSON.Bytes()) {
			t.Errorf("CLI -json output differed on shuffled inputs")
		}
		if !bytes.Equal(gotText.Bytes(), wantText.Bytes()) {
			t.Errorf("CLI text output differed on shuffled inputs")
		}
	})
}

func TestCLIReferenceDataImport(t *testing.T) {
	refDir := os.Getenv("GOLEAN_TEST_DIFF_REFERENCE")
	if refDir == "" {
		t.Skip("set GOLEAN_TEST_DIFF_REFERENCE to the reference snapshot directory")
	}
	beforePath := filepath.Join(refDir, "modules-before.jsonl")
	afterPath := filepath.Join(refDir, "modules-after.jsonl")

	// Default text mode: no semantic findings -> exit 0, but reports incomplete coverage.
	var out, errBuf bytes.Buffer
	if code := run(context.Background(), []string{beforePath, afterPath}, &out, &errBuf); code != 0 {
		t.Fatalf("default mode exit = %d, want 0 (stderr=%q)", code, errBuf.String())
	}
	if !strings.Contains(out.String(), "status=incomplete complete=false") {
		t.Errorf("text stdout missing incomplete status:\n%s", out.String())
	}
	if !strings.Contains(out.String(), "presentation_only=132") {
		t.Errorf("text stdout missing presentation_only=132")
	}
	if !strings.Contains(errBuf.String(), "compared=341") || !strings.Contains(errBuf.String(), "unavailable=") {
		t.Errorf("stderr summary missing denominators/unavailable: %q", errBuf.String())
	}

	// -json mode: exit 0 and decodes to exact 341/132/0/incomplete Report.
	out.Reset()
	errBuf.Reset()
	if code := run(context.Background(), []string{"-json", beforePath, afterPath}, &out, &errBuf); code != 0 {
		t.Fatalf("-json exit = %d, want 0 (stderr=%q)", code, errBuf.String())
	}
	var rep leandiff.Report
	if err := json.Unmarshal(out.Bytes(), &rep); err != nil {
		t.Fatalf("json.Unmarshal: %v", err)
	}
	if rep.Summary.ComparedCount != 341 || rep.Summary.Categories[leandiff.CategoryPresentationOnly] != 132 || rep.Complete {
		t.Fatalf("unexpected CLI JSON summary: compared=%d pres=%d complete=%t",
			rep.Summary.ComparedCount, rep.Summary.Categories[leandiff.CategoryPresentationOnly], rep.Complete)
	}

	// -strict -json mode: incomplete coverage -> exit 1, still emits valid JSON.
	out.Reset()
	errBuf.Reset()
	if code := run(context.Background(), []string{"-strict", "-json", beforePath, afterPath}, &out, &errBuf); code != 1 {
		t.Fatalf("-strict -json exit = %d, want 1 (stderr=%q)", code, errBuf.String())
	}
	var strictRep leandiff.Report
	if err := json.Unmarshal(out.Bytes(), &strictRep); err != nil {
		t.Fatalf("strict json.Unmarshal: %v", err)
	}
	if strictRep.Status != leandiff.StatusIncomplete {
		t.Errorf("strict status = %q, want %q", strictRep.Status, leandiff.StatusIncomplete)
	}
}

func TestCLIMixedPerRecordPresence(t *testing.T) {
	const rowOne = `{
  "module": "M",
  "name": "one",
  "kind": "def",
  "type": "Nat",
  "canonicalTypeHash": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "exactTypeHash": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "canonicalBodyHash": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
  "exactBodyHash": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"
}`
	const rowTwo = `{
  "module": "M",
  "name": "two",
  "kind": "def",
  "type": "Nat",
  "canonicalTypeHash": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "exactTypeHash": "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
  "canonicalBodyHash": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
  "exactBodyHash": "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb",
  "axioms": [],
  "typeUses": [],
  "bodyUses": [],
  "unsafe": false,
  "extern": false,
  "implementedBy": null
}`

	dir := t.TempDir()
	mixedPath := filepath.Join(dir, "mixed.json")

	checkCLI := func(t *testing.T, path string) (jsonOut, textOut []byte) {
		t.Helper()
		var out, errBuf bytes.Buffer
		if code := run(context.Background(), []string{"-strict", "-json", path, path}, &out, &errBuf); code != 1 {
			t.Fatalf("-strict -json exit = %d, want 1 (stdout=%q stderr=%q)", code, out.String(), errBuf.String())
		}
		if errBuf.Len() != 0 {
			t.Errorf("expected empty stderr on -json, got %q", errBuf.String())
		}
		var rep leandiff.Report
		if err := json.Unmarshal(out.Bytes(), &rep); err != nil {
			t.Fatalf("invalid JSON output: %v\n%s", err, out.String())
		}
		if rep.Complete || rep.Status != leandiff.StatusIncomplete {
			t.Errorf("got Complete=%t Status=%q, want false / %q", rep.Complete, rep.Status, leandiff.StatusIncomplete)
		}
		if rep.Summary.ComparedCount != 2 || rep.Summary.VerifiedUnchangedCount != 1 {
			t.Errorf("summary compared=%d verified_unchanged=%d, want (2, 1)",
				rep.Summary.ComparedCount, rep.Summary.VerifiedUnchangedCount)
		}
		if len(rep.Declarations) != 1 || rep.Declarations[0].Module != "M" || rep.Declarations[0].Name != "one" {
			t.Fatalf("unexpected declarations: %+v", rep.Declarations)
		}
		wantMissing := []string{"axioms", "dependencies", "trust_flags"}
		if !slices.Equal(rep.Declarations[0].Categories, []leandiff.Category{leandiff.CategoryUnknownCoverage}) {
			t.Errorf("M:one categories = %v, want [unknown_coverage]", rep.Declarations[0].Categories)
		}
		if !slices.Equal(rep.Declarations[0].UnavailableEvidence, wantMissing) {
			t.Errorf("M:one unavailableEvidence = %v, want %v", rep.Declarations[0].UnavailableEvidence, wantMissing)
		}
		jsonOut = slices.Clone(out.Bytes())

		out.Reset()
		errBuf.Reset()
		if code := run(context.Background(), []string{"-strict", path, path}, &out, &errBuf); code != 1 {
			t.Fatalf("-strict text exit = %d, want 1 (stdout=%q stderr=%q)", code, out.String(), errBuf.String())
		}
		if !strings.Contains(out.String(), "status=incomplete complete=false") {
			t.Errorf("text stdout missing incomplete status:\n%s", out.String())
		}
		if !strings.Contains(out.String(), "M:one [unknown_coverage] unavailable=axioms,dependencies,trust_flags") {
			t.Errorf("text stdout missing M:one unverified entry:\n%s", out.String())
		}
		textOut = slices.Clone(out.Bytes())
		return jsonOut, textOut
	}

	if err := os.WriteFile(mixedPath, []byte("[\n"+rowOne+",\n"+rowTwo+"\n]\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	wantJSON, wantText := checkCLI(t, mixedPath)

	// Rewrite the same path with shuffled row order and verify byte-identical output.
	if err := os.WriteFile(mixedPath, []byte("[\n"+rowTwo+",\n"+rowOne+"\n]\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	gotJSON, gotText := checkCLI(t, mixedPath)
	if !bytes.Equal(gotJSON, wantJSON) {
		t.Errorf("CLI -strict -json output differed on shuffled mixed rows")
	}
	if !bytes.Equal(gotText, wantText) {
		t.Errorf("CLI -strict text output differed on shuffled mixed rows")
	}

	t.Run("mixed_json_fixture", func(t *testing.T) {
		fixturePath := filepath.Join("..", "..", "testdata", "leandiff", "mixed.json")
		checkCLI(t, fixturePath)
	})
}
