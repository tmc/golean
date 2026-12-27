package leandiff_test

import (
	"bytes"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/tmc/golean/exp/internal/leandiff"
)

func TestReferenceDataImportComparison(t *testing.T) {
	referenceDataDir := os.Getenv("GOLEAN_TEST_DIFF_REFERENCE")
	if referenceDataDir == "" {
		t.Skip("set GOLEAN_TEST_DIFF_REFERENCE to the reference snapshot directory")
	}
	beforePath := filepath.Join(referenceDataDir, "modules-before.jsonl")
	afterPath := filepath.Join(referenceDataDir, "modules-after.jsonl")

	before, err := leandiff.LoadFile(beforePath)
	if err != nil {
		t.Fatalf("LoadFile(before): %v", err)
	}
	after, err := leandiff.LoadFile(afterPath)
	if err != nil {
		t.Fatalf("LoadFile(after): %v", err)
	}

	if before.Format != leandiff.FormatTuple6 || after.Format != leandiff.FormatTuple6 {
		t.Fatalf("formats = (%q, %q), want (%q, %q)", before.Format, after.Format, leandiff.FormatTuple6, leandiff.FormatTuple6)
	}

	rep, err := leandiff.Compare(before, after)
	if err != nil {
		t.Fatalf("Compare: %v", err)
	}

	// Exact totals verified against comparison.md:
	// 341 declarations compared across 4 modules, 132 presentation-only changes,
	// 0 structural/alpha/added/removed changes.
	if rep.Summary.BeforeCount != 341 || rep.Summary.AfterCount != 341 || rep.Summary.ComparedCount != 341 {
		t.Fatalf("counts = (before=%d after=%d compared=%d), want (341, 341, 341)",
			rep.Summary.BeforeCount, rep.Summary.AfterCount, rep.Summary.ComparedCount)
	}
	if rep.Summary.ChangedCount != 132 {
		t.Errorf("ChangedCount = %d, want 132", rep.Summary.ChangedCount)
	}
	if rep.Summary.NoObservedChangeCount != 341-132 {
		t.Errorf("NoObservedChangeCount = %d, want %d", rep.Summary.NoObservedChangeCount, 341-132)
	}
	if rep.Summary.Categories[leandiff.CategoryPresentationOnly] != 132 {
		t.Errorf("presentation_only = %d, want 132", rep.Summary.Categories[leandiff.CategoryPresentationOnly])
	}

	zeroCategories := []leandiff.Category{
		leandiff.CategoryStructuralTypeChange,
		leandiff.CategoryAlphaMetadataTypeChange,
		leandiff.CategoryAdded,
		leandiff.CategoryRemoved,
		leandiff.CategoryKindChanged,
		leandiff.CategoryChangedDefinitionBehindTheorem,
		leandiff.CategoryDefinitionBodyChange,
		leandiff.CategoryProofBodyChange,
		leandiff.CategoryAxiomAdded,
		leandiff.CategoryAxiomRemoved,
		leandiff.CategoryTrustFlagChange,
	}
	for _, c := range zeroCategories {
		if got := rep.Summary.Categories[c]; got != 0 {
			t.Errorf("category %q = %d, want 0", c, got)
		}
	}

	// Verify exact per-module counts from comparison.md.
	type wantMod struct {
		decls   int
		pres    int
		changed int
	}
	wantMods := map[string]wantMod{
		"Hello":               {decls: 5, pres: 0, changed: 0},
		"MLSProof.SecretTree": {decls: 292, pres: 132, changed: 132},
		"Proofs.RFC9381":      {decls: 9, pres: 0, changed: 0},
		"SC.Hierarchy":        {decls: 35, pres: 0, changed: 0},
	}
	if len(rep.Modules) != len(wantMods) {
		t.Fatalf("len(Modules) = %d, want %d", len(rep.Modules), len(wantMods))
	}
	for _, m := range rep.Modules {
		w, ok := wantMods[m.Module]
		if !ok {
			t.Errorf("unexpected module %q", m.Module)
			continue
		}
		if m.BeforeCount != w.decls || m.AfterCount != w.decls || m.ComparedCount != w.decls {
			t.Errorf("module %s counts = (%d,%d,%d), want (%d,%d,%d)",
				m.Module, m.BeforeCount, m.AfterCount, m.ComparedCount, w.decls, w.decls, w.decls)
		}
		if m.Categories[leandiff.CategoryPresentationOnly] != w.pres {
			t.Errorf("module %s presentation_only = %d, want %d", m.Module, m.Categories[leandiff.CategoryPresentationOnly], w.pres)
		}
		if m.ChangedCount != w.changed {
			t.Errorf("module %s changed = %d, want %d", m.Module, m.ChangedCount, w.changed)
		}
		if m.VerifiedUnchangedCount != 0 {
			t.Errorf("module %s VerifiedUnchangedCount = %d, want 0 (incomplete coverage)", m.Module, m.VerifiedUnchangedCount)
		}
		if m.BuildSHA256Changed {
			t.Errorf("module %s BuildSHA256Changed = true, want false", m.Module)
		}
	}

	// Soundness assertions: tuple6-jsonl lacks kind, body, dependencies, axioms,
	// so report MUST be incomplete and MUST NEVER claim semantic equivalence.
	if rep.Complete {
		t.Errorf("Complete = true, want false")
	}
	if rep.Status != leandiff.StatusIncomplete {
		t.Errorf("Status = %q, want %q", rep.Status, leandiff.StatusIncomplete)
	}
	if rep.Summary.VerifiedUnchangedCount != 0 {
		t.Errorf("VerifiedUnchangedCount = %d, want 0", rep.Summary.VerifiedUnchangedCount)
	}
	if rep.Summary.Categories[leandiff.CategoryUnknownCoverage] != 341 {
		t.Errorf("unknown_coverage = %d, want 341", rep.Summary.Categories[leandiff.CategoryUnknownCoverage])
	}
	for _, missing := range []string{"axioms", "body", "dependencies", "kind"} {
		if !slices.Contains(rep.UnavailableEvidence, missing) {
			t.Errorf("UnavailableEvidence = %v, missing %q", rep.UnavailableEvidence, missing)
		}
	}
	if rep.HasFindings() {
		t.Errorf("HasFindings() = true, want false")
	}
	if !rep.HasStrictFindings() {
		t.Errorf("HasStrictFindings() = false, want true (incomplete coverage)")
	}

	// Spot-check a known presentation-only declaration from comparison.md.
	good := findDecl(t, rep, "MLSProof.SecretTree", "MLS.SecretTree.Good")
	if !good.HasCategory(leandiff.CategoryPresentationOnly) || !good.HasCategory(leandiff.CategoryUnknownCoverage) {
		t.Errorf("MLS.SecretTree.Good categories = %v, want presentation_only + unknown_coverage", good.Categories)
	}
	if !good.TypeTextChanged {
		t.Errorf("MLS.SecretTree.Good TypeTextChanged = false, want true")
	}
	if !strings.Contains(good.BeforeType, "LeafIndex") || !strings.Contains(good.AfterType, "BitVec 32") {
		t.Errorf("MLS.SecretTree.Good types unexpected:\nbefore: %s\nafter:  %s", good.BeforeType, good.AfterType)
	}
	if good.BeforeCanonicalTypeHash != good.AfterCanonicalTypeHash || good.BeforeExactTypeHash != good.AfterExactTypeHash {
		t.Errorf("MLS.SecretTree.Good hashes should match")
	}

	var text bytes.Buffer
	if err := leandiff.WriteText(&text, rep); err != nil {
		t.Fatalf("WriteText: %v", err)
	}
	if !strings.Contains(text.String(), "status=incomplete complete=false") {
		t.Errorf("text report missing incomplete header")
	}
	if !strings.Contains(text.String(), "do not establish semantic equivalence") {
		t.Errorf("text report missing semantic-equivalence disclaimer")
	}
}
