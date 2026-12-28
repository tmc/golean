package leandiff_test

import (
	"bytes"
	"context"
	"encoding/json"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/tmc/golean/environment"
	"github.com/tmc/golean/exp/internal/leandiff"
)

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

func makeSnapshot(source string, records ...leandiff.Record) *leandiff.Snapshot {
	return &leandiff.Snapshot{
		Schema:       leandiff.SnapshotSchema,
		Format:       leandiff.FormatSnapshot,
		Source:       source,
		Capabilities: fullCaps(),
		Records:      records,
	}
}

func baseTheorem(mod, name string) leandiff.Record {
	return leandiff.Record{
		Module:            mod,
		Name:              name,
		Kind:              "theorem",
		Type:              "∀ x : Nat, x = x",
		CanonicalTypeHash: "ctype-t1",
		ExactTypeHash:     "etype-t1",
		CanonicalBodyHash: "cbody-t1",
		ExactBodyHash:     "ebody-t1",
		TypeUses:          []string{},
		BodyUses:          []string{},
		Axioms:            []string{},
	}
}

func baseDef(mod, name string) leandiff.Record {
	return leandiff.Record{
		Module:            mod,
		Name:              name,
		Kind:              "def",
		Type:              "Nat → Nat",
		CanonicalTypeHash: "ctype-def",
		ExactTypeHash:     "etype-def",
		CanonicalBodyHash: "cbody-def-v1",
		ExactBodyHash:     "ebody-def-v1",
		TypeUses:          []string{},
		BodyUses:          []string{},
		Axioms:            []string{},
	}
}

func findDecl(t *testing.T, r *leandiff.Report, mod, name string) leandiff.DeclDiff {
	t.Helper()
	for _, d := range r.Declarations {
		if d.Module == mod && d.Name == name {
			return d
		}
	}
	t.Fatalf("declaration %s:%s not found in report (have %d entries)", mod, name, len(r.Declarations))
	return leandiff.DeclDiff{}
}

func TestCompareCategories(t *testing.T) {
	implA := "c_impl_a"
	implB := "c_impl_b"

	tests := []struct {
		name         string
		before       []leandiff.Record
		after        []leandiff.Record
		targetMod    string
		targetName   string
		wantCats     []leandiff.Category
		wantComplete bool
		wantFindings bool
		wantStrict   bool
		check        func(t *testing.T, r *leandiff.Report, d leandiff.DeclDiff)
	}{
		{
			name: "presentation_only",
			before: []leandiff.Record{
				func() leandiff.Record {
					r := baseTheorem("M", "M.thm")
					r.Type = "LeafIndex → Prop"
					return r
				}(),
			},
			after: []leandiff.Record{
				func() leandiff.Record {
					r := baseTheorem("M", "M.thm")
					r.Type = "BitVec 32 → Prop"
					return r
				}(),
			},
			targetMod:    "M",
			targetName:   "M.thm",
			wantCats:     []leandiff.Category{leandiff.CategoryPresentationOnly},
			wantComplete: true,
			wantFindings: false,
			wantStrict:   false,
			check: func(t *testing.T, r *leandiff.Report, d leandiff.DeclDiff) {
				if !d.TypeTextChanged {
					t.Errorf("expected TypeTextChanged=true")
				}
				if d.BeforeType != "LeafIndex → Prop" || d.AfterType != "BitVec 32 → Prop" {
					t.Errorf("unexpected before/after types: %q -> %q", d.BeforeType, d.AfterType)
				}
			},
		},
		{
			name: "alpha_metadata_type_change",
			before: []leandiff.Record{
				func() leandiff.Record {
					r := baseTheorem("M", "M.thm")
					r.Type = "∀ x : Nat, x = x"
					r.CanonicalTypeHash = "canon-same"
					r.ExactTypeHash = "exact-v1"
					return r
				}(),
			},
			after: []leandiff.Record{
				func() leandiff.Record {
					r := baseTheorem("M", "M.thm")
					r.Type = "∀ y : Nat, y = y"
					r.CanonicalTypeHash = "canon-same"
					r.ExactTypeHash = "exact-v2"
					return r
				}(),
			},
			targetMod:    "M",
			targetName:   "M.thm",
			wantCats:     []leandiff.Category{leandiff.CategoryAlphaMetadataTypeChange},
			wantComplete: true,
			wantFindings: false,
			wantStrict:   true,
			check: func(t *testing.T, r *leandiff.Report, d leandiff.DeclDiff) {
				if d.HasCategory(leandiff.CategoryPresentationOnly) {
					t.Errorf("alpha change must not also be presentation_only")
				}
			},
		},
		{
			name: "structural_type_change",
			before: []leandiff.Record{
				func() leandiff.Record {
					r := baseTheorem("M", "M.thm")
					r.Type = "∀ x : Nat, x = x"
					r.CanonicalTypeHash = "canon-v1"
					r.ExactTypeHash = "exact-v1"
					return r
				}(),
			},
			after: []leandiff.Record{
				func() leandiff.Record {
					r := baseTheorem("M", "M.thm")
					r.Type = "∀ x : Nat, x + 0 = x"
					r.CanonicalTypeHash = "canon-v2"
					r.ExactTypeHash = "exact-v2"
					return r
				}(),
			},
			targetMod:    "M",
			targetName:   "M.thm",
			wantCats:     []leandiff.Category{leandiff.CategoryStructuralTypeChange},
			wantComplete: true,
			wantFindings: true,
			wantStrict:   true,
		},
		{
			name: "proof_body_change",
			before: []leandiff.Record{
				baseTheorem("M", "M.thm"),
			},
			after: []leandiff.Record{
				func() leandiff.Record {
					r := baseTheorem("M", "M.thm")
					r.CanonicalBodyHash = "cbody-t2"
					r.ExactBodyHash = "ebody-t2"
					return r
				}(),
			},
			targetMod:    "M",
			targetName:   "M.thm",
			wantCats:     []leandiff.Category{leandiff.CategoryProofBodyChange},
			wantComplete: true,
			wantFindings: true,
			wantStrict:   true,
		},
		{
			name: "definition_body_change",
			before: []leandiff.Record{
				baseDef("M", "M.f"),
			},
			after: []leandiff.Record{
				func() leandiff.Record {
					r := baseDef("M", "M.f")
					r.CanonicalBodyHash = "cbody-def-v2"
					r.ExactBodyHash = "ebody-def-v2"
					return r
				}(),
			},
			targetMod:    "M",
			targetName:   "M.f",
			wantCats:     []leandiff.Category{leandiff.CategoryDefinitionBodyChange},
			wantComplete: true,
			wantFindings: true,
			wantStrict:   true,
		},
		{
			name: "axiom_added_and_removed",
			before: []leandiff.Record{
				func() leandiff.Record {
					r := baseTheorem("M", "M.thm")
					r.Axioms = []string{"propext", "M.oldAxiom"}
					return r
				}(),
			},
			after: []leandiff.Record{
				func() leandiff.Record {
					r := baseTheorem("M", "M.thm")
					r.Axioms = []string{"propext", "sorryAx", "M.newAxiom"}
					return r
				}(),
			},
			targetMod:    "M",
			targetName:   "M.thm",
			wantCats:     []leandiff.Category{leandiff.CategoryAxiomAdded, leandiff.CategoryAxiomRemoved},
			wantComplete: true,
			wantFindings: true,
			wantStrict:   true,
			check: func(t *testing.T, r *leandiff.Report, d leandiff.DeclDiff) {
				wantAdded := []string{"M.newAxiom", "sorryAx"}
				wantRemoved := []string{"M.oldAxiom"}
				if !slices.Equal(d.AddedAxioms, wantAdded) {
					t.Errorf("AddedAxioms = %v, want %v", d.AddedAxioms, wantAdded)
				}
				if !slices.Equal(d.RemovedAxioms, wantRemoved) {
					t.Errorf("RemovedAxioms = %v, want %v", d.RemovedAxioms, wantRemoved)
				}
			},
		},
		{
			name: "trust_flag_change",
			before: []leandiff.Record{
				func() leandiff.Record {
					r := baseDef("M", "M.f")
					r.Unsafe = false
					r.Extern = false
					r.ImplementedBy = &implA
					return r
				}(),
			},
			after: []leandiff.Record{
				func() leandiff.Record {
					r := baseDef("M", "M.f")
					r.Unsafe = true
					r.Extern = true
					r.ImplementedBy = &implB
					r.TrueConclusion = true
					return r
				}(),
			},
			targetMod:    "M",
			targetName:   "M.f",
			wantCats:     []leandiff.Category{leandiff.CategoryTrustFlagChange},
			wantComplete: true,
			wantFindings: true,
			wantStrict:   true,
			check: func(t *testing.T, r *leandiff.Report, d leandiff.DeclDiff) {
				if len(d.TrustChanges) != 4 {
					t.Errorf("expected 4 trust changes, got %v", d.TrustChanges)
				}
			},
		},
		{
			name:         "added_declaration",
			before:       []leandiff.Record{},
			after:        []leandiff.Record{baseTheorem("M", "M.added")},
			targetMod:    "M",
			targetName:   "M.added",
			wantCats:     []leandiff.Category{leandiff.CategoryAdded},
			wantComplete: true,
			wantFindings: true,
			wantStrict:   true,
		},
		{
			name:         "removed_declaration",
			before:       []leandiff.Record{baseTheorem("M", "M.removed")},
			after:        []leandiff.Record{},
			targetMod:    "M",
			targetName:   "M.removed",
			wantCats:     []leandiff.Category{leandiff.CategoryRemoved},
			wantComplete: true,
			wantFindings: true,
			wantStrict:   true,
		},
		{
			name: "kind_changed_theorem_to_axiom",
			before: []leandiff.Record{
				baseTheorem("M", "M.claim"),
			},
			after: []leandiff.Record{
				{
					Module:            "M",
					Name:              "M.claim",
					Kind:              "axiom",
					Type:              "∀ x : Nat, x = x",
					CanonicalTypeHash: "ctype-t1",
					ExactTypeHash:     "etype-t1",
					TypeUses:          []string{},
					BodyUses:          []string{},
					Axioms:            []string{"M.claim"},
				},
			},
			targetMod:    "M",
			targetName:   "M.claim",
			wantCats:     []leandiff.Category{leandiff.CategoryKindChanged, leandiff.CategoryAxiomAdded},
			wantComplete: true,
			wantFindings: true,
			wantStrict:   true,
			check: func(t *testing.T, r *leandiff.Report, d leandiff.DeclDiff) {
				if d.BeforeKind != "theorem" || d.AfterKind != "axiom" {
					t.Errorf("kinds = %q -> %q, want theorem -> axiom", d.BeforeKind, d.AfterKind)
				}
			},
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			rep, err := leandiff.Compare(makeSnapshot("before", tc.before...), makeSnapshot("after", tc.after...))
			if err != nil {
				t.Fatalf("Compare: %v", err)
			}
			if rep.Complete != tc.wantComplete {
				t.Errorf("Complete = %t, want %t (unavailable=%v, limitations=%v)", rep.Complete, tc.wantComplete, rep.UnavailableEvidence, rep.Limitations)
			}
			if rep.HasFindings() != tc.wantFindings {
				t.Errorf("HasFindings = %t, want %t", rep.HasFindings(), tc.wantFindings)
			}
			if rep.HasStrictFindings() != tc.wantStrict {
				t.Errorf("HasStrictFindings = %t, want %t", rep.HasStrictFindings(), tc.wantStrict)
			}
			d := findDecl(t, rep, tc.targetMod, tc.targetName)
			if !slices.Equal(d.Categories, tc.wantCats) {
				t.Errorf("Categories = %v, want %v", d.Categories, tc.wantCats)
			}
			if tc.check != nil {
				tc.check(t, rep, d)
			}
		})
	}
}

func TestChangedDefinitionBehindIdenticalTheorem(t *testing.T) {
	// TypeExpr AST for `M.f` / `M.g` stays 100% identical across versions.
	typeExprDirect := []environment.Node{
		{Kind: "const", Value: "M.f", Constant: "M.f"},
	}
	typeExprTrans := []environment.Node{
		{Kind: "const", Value: "M.g", Constant: "M.g"},
	}
	bodyV1 := []environment.Node{{Kind: "lit", Value: "1"}}
	bodyV2 := []environment.Node{{Kind: "lit", Value: "2"}}
	bodyG := []environment.Node{{Kind: "const", Value: "M.f", Constant: "M.f"}}
	bodyT := []environment.Node{{Kind: "const", Value: "rfl", Constant: "rfl"}}

	t.Run("direct_dependency", func(t *testing.T) {
		fBefore := leandiff.Record{
			Module: "M", Name: "M.f", Kind: "def",
			Type:     "Nat → Nat",
			TypeExpr: []environment.Node{{Kind: "const", Value: "Nat", Constant: "Nat"}},
			Body:     bodyV1,
			TypeUses: []string{}, BodyUses: []string{}, Axioms: []string{},
		}
		fAfter := fBefore
		fAfter.Body = bodyV2

		thm := leandiff.Record{
			Module: "M", Name: "M.T", Kind: "theorem",
			Type:     "∀ x, M.f x = M.f x",
			TypeExpr: typeExprDirect,
			Body:     bodyT,
			TypeUses: []string{"M.f"},
			BodyUses: []string{},
			Axioms:   []string{},
		}

		rep, err := leandiff.Compare(makeSnapshot("v1", fBefore, thm), makeSnapshot("v2", fAfter, thm))
		if err != nil {
			t.Fatalf("Compare: %v", err)
		}
		if !rep.Complete || rep.Status != leandiff.StatusComplete {
			t.Fatalf("expected complete report, got status=%s unavailable=%v", rep.Status, rep.UnavailableEvidence)
		}

		df := findDecl(t, rep, "M", "M.f")
		if !df.HasCategory(leandiff.CategoryDefinitionBodyChange) {
			t.Errorf("M.f categories = %v, want definition_body_change", df.Categories)
		}

		dt := findDecl(t, rep, "M", "M.T")
		if !dt.HasCategory(leandiff.CategoryChangedDefinitionBehindTheorem) {
			t.Fatalf("M.T categories = %v, want changed_definition_behind_theorem", dt.Categories)
		}
		if dt.TypeTextChanged {
			t.Errorf("M.T TypeTextChanged = true, want false")
		}
		if dt.BeforeCanonicalTypeHash == "" || dt.BeforeCanonicalTypeHash != dt.AfterCanonicalTypeHash {
			t.Errorf("M.T canonical type hashes should match and be non-empty: %q vs %q", dt.BeforeCanonicalTypeHash, dt.AfterCanonicalTypeHash)
		}
		if dt.BeforeExactTypeHash == "" || dt.BeforeExactTypeHash != dt.AfterExactTypeHash {
			t.Errorf("M.T exact type hashes should match and be non-empty: %q vs %q", dt.BeforeExactTypeHash, dt.AfterExactTypeHash)
		}
		if !slices.Equal(dt.ChangedDeps, []string{"M.f"}) {
			t.Errorf("M.T ChangedDeps = %v, want [M.f]", dt.ChangedDeps)
		}
		if !slices.Equal(dt.ChangedTypeDeps, []string{"M.f"}) {
			t.Errorf("M.T ChangedTypeDeps = %v, want [M.f]", dt.ChangedTypeDeps)
		}
	})

	t.Run("transitive_dependency", func(t *testing.T) {
		// Theorem T -> def g (unchanged body) -> def f (body changes).
		fBefore := leandiff.Record{
			Module: "M", Name: "M.f", Kind: "def",
			Type:     "Nat → Nat",
			TypeExpr: []environment.Node{{Kind: "const", Value: "Nat", Constant: "Nat"}},
			Body:     bodyV1,
			TypeUses: []string{}, BodyUses: []string{}, Axioms: []string{},
		}
		fAfter := fBefore
		fAfter.Body = bodyV2

		gRec := leandiff.Record{
			Module: "M", Name: "M.g", Kind: "def",
			Type:     "Nat → Nat",
			TypeExpr: []environment.Node{{Kind: "const", Value: "Nat", Constant: "Nat"}},
			Body:     bodyG,
			TypeUses: []string{},
			BodyUses: []string{"M.f"},
			Axioms:   []string{},
		}

		thm := leandiff.Record{
			Module: "M", Name: "M.T", Kind: "theorem",
			Type:     "∀ x, M.g x = M.g x",
			TypeExpr: typeExprTrans,
			Body:     bodyT,
			TypeUses: []string{"M.g"},
			BodyUses: []string{},
			Axioms:   []string{},
		}

		rep, err := leandiff.Compare(makeSnapshot("v1", fBefore, gRec, thm), makeSnapshot("v2", fAfter, gRec, thm))
		if err != nil {
			t.Fatalf("Compare: %v", err)
		}
		if !rep.Complete {
			t.Fatalf("expected complete report, got unavailable=%v", rep.UnavailableEvidence)
		}
		dt := findDecl(t, rep, "M", "M.T")
		if !dt.HasCategory(leandiff.CategoryChangedDefinitionBehindTheorem) {
			t.Fatalf("M.T categories = %v, want changed_definition_behind_theorem", dt.Categories)
		}
		if !slices.Equal(dt.ChangedDeps, []string{"M.f"}) {
			t.Errorf("M.T ChangedDeps = %v, want [M.f]", dt.ChangedDeps)
		}
		if !slices.Equal(dt.ChangedTypeDeps, []string{"M.f"}) {
			t.Errorf("M.T ChangedTypeDeps = %v, want [M.f]", dt.ChangedTypeDeps)
		}
		if !rep.HasFindings() {
			t.Errorf("expected HasFindings()=true for transitive changed definition behind theorem")
		}
	})

	t.Run("proof_only_dependency_change", func(t *testing.T) {
		// Theorem T uses M.helper only in its proof body (BodyUses), not in TypeUses.
		hBefore := baseDef("M", "M.helper")
		hAfter := hBefore
		hAfter.CanonicalBodyHash = "cbody-def-v2"
		hAfter.ExactBodyHash = "ebody-def-v2"

		thm := baseTheorem("M", "M.T")
		thm.BodyUses = []string{"M.helper"}

		rep, err := leandiff.Compare(makeSnapshot("v1", hBefore, thm), makeSnapshot("v2", hAfter, thm))
		if err != nil {
			t.Fatalf("Compare: %v", err)
		}
		dt := findDecl(t, rep, "M", "M.T")
		if !dt.HasCategory(leandiff.CategoryChangedDefinitionBehindTheorem) {
			t.Fatalf("M.T categories = %v, want changed_definition_behind_theorem", dt.Categories)
		}
		if len(dt.ChangedTypeDeps) != 0 {
			t.Errorf("M.T ChangedTypeDeps = %v, want empty", dt.ChangedTypeDeps)
		}
		if !slices.Equal(dt.ChangedProofDeps, []string{"M.helper"}) {
			t.Errorf("M.T ChangedProofDeps = %v, want [M.helper]", dt.ChangedProofDeps)
		}
		if !slices.Equal(dt.ChangedDeps, []string{"M.helper"}) {
			t.Errorf("M.T ChangedDeps = %v, want [M.helper]", dt.ChangedDeps)
		}
	})
}

func TestUnknownCoverageAndIncompleteStatus(t *testing.T) {
	t.Run("matching_hashes_without_body_axioms_deps", func(t *testing.T) {
		// Matching type hashes alone MUST NOT claim semantic equivalence.
		rec := leandiff.Record{
			Module:            "M",
			Name:              "M.thm",
			Type:              "∀ x : Nat, x = x",
			CanonicalTypeHash: "same-canon",
			ExactTypeHash:     "same-exact",
		}
		caps := leandiff.Capabilities{
			HasTypeText:   true,
			HasTypeHashes: true,
		}
		b := &leandiff.Snapshot{Schema: leandiff.SnapshotSchema, Format: leandiff.FormatTuple6, Capabilities: caps, Records: []leandiff.Record{rec}}
		a := &leandiff.Snapshot{Schema: leandiff.SnapshotSchema, Format: leandiff.FormatTuple6, Capabilities: caps, Records: []leandiff.Record{rec}}

		rep, err := leandiff.Compare(b, a)
		if err != nil {
			t.Fatalf("Compare: %v", err)
		}
		if rep.Complete || rep.Status != leandiff.StatusIncomplete {
			t.Fatalf("got Complete=%t Status=%q, want Complete=false Status=incomplete", rep.Complete, rep.Status)
		}
		if rep.Summary.VerifiedUnchangedCount != 0 {
			t.Errorf("VerifiedUnchangedCount = %d, want 0 (must not claim semantic equivalence)", rep.Summary.VerifiedUnchangedCount)
		}
		if rep.Summary.Categories[leandiff.CategoryUnknownCoverage] != 1 {
			t.Errorf("unknown_coverage count = %d, want 1", rep.Summary.Categories[leandiff.CategoryUnknownCoverage])
		}
		for _, want := range []string{"axioms", "body", "dependencies", "kind"} {
			if !slices.Contains(rep.UnavailableEvidence, want) {
				t.Errorf("UnavailableEvidence = %v, missing %q", rep.UnavailableEvidence, want)
			}
		}
		d := findDecl(t, rep, "M", "M.thm")
		if !d.HasCategory(leandiff.CategoryUnknownCoverage) {
			t.Errorf("M.thm categories = %v, want unknown_coverage", d.Categories)
		}
		if !rep.HasStrictFindings() {
			t.Errorf("HasStrictFindings() = false, want true on incomplete coverage")
		}
		var text bytes.Buffer
		if err := leandiff.WriteText(&text, rep); err != nil {
			t.Fatalf("WriteText: %v", err)
		}
		if !strings.Contains(text.String(), "do not establish semantic equivalence") {
			t.Errorf("WriteText output missing incomplete-coverage soundness disclaimer:\n%s", text.String())
		}
	})

	t.Run("external_uninspected_dependency", func(t *testing.T) {
		thm := baseTheorem("M", "M.thm")
		thm.TypeUses = []string{"External.spec"}

		rep, err := leandiff.Compare(makeSnapshot("v1", thm), makeSnapshot("v2", thm))
		if err != nil {
			t.Fatalf("Compare: %v", err)
		}
		if rep.Complete || rep.Status != leandiff.StatusIncomplete {
			t.Fatalf("expected incomplete report when theorem depends on external symbol, got Complete=%t Status=%q", rep.Complete, rep.Status)
		}
		if rep.Summary.VerifiedUnchangedCount != 0 {
			t.Errorf("VerifiedUnchangedCount = %d, want 0", rep.Summary.VerifiedUnchangedCount)
		}
		if !slices.Contains(rep.UnavailableEvidence, "external_dependencies") {
			t.Errorf("UnavailableEvidence = %v, want external_dependencies", rep.UnavailableEvidence)
		}
		d := findDecl(t, rep, "M", "M.thm")
		if !d.HasCategory(leandiff.CategoryUnknownCoverage) {
			t.Errorf("M.thm categories = %v, want unknown_coverage", d.Categories)
		}
		if !slices.Equal(d.UnverifiedDeps, []string{"External.spec"}) {
			t.Errorf("M.thm UnverifiedDeps = %v, want [External.spec]", d.UnverifiedDeps)
		}
	})

	t.Run("def_dependency_missing_body", func(t *testing.T) {
		// Both snapshots claim HasBody=true, but M.f has no body hash -> M.f AND M.thm must be incomplete.
		fRec := baseDef("M", "M.f")
		fRec.CanonicalBodyHash = ""
		fRec.ExactBodyHash = ""

		thm := baseTheorem("M", "M.thm")
		thm.TypeUses = []string{"M.f"}

		rep, err := leandiff.Compare(makeSnapshot("v1", fRec, thm), makeSnapshot("v2", fRec, thm))
		if err != nil {
			t.Fatalf("Compare: %v", err)
		}
		if rep.Complete || rep.Status != leandiff.StatusIncomplete {
			t.Fatalf("expected incomplete report when def body is missing, got Complete=%t Status=%q", rep.Complete, rep.Status)
		}
		dt := findDecl(t, rep, "M", "M.thm")
		if !dt.HasCategory(leandiff.CategoryUnknownCoverage) {
			t.Errorf("M.thm categories = %v, want unknown_coverage", dt.Categories)
		}
		if !slices.Equal(dt.UnverifiedDeps, []string{"M.f"}) {
			t.Errorf("M.thm UnverifiedDeps = %v, want [M.f]", dt.UnverifiedDeps)
		}
	})
}

func TestDeterministicOrdering(t *testing.T) {
	beforeRecs := []leandiff.Record{
		func() leandiff.Record {
			r := baseDef("B", "B.f")
			return r
		}(),
		func() leandiff.Record {
			r := baseTheorem("B", "B.t")
			r.TypeUses = []string{"B.f"}
			return r
		}(),
		func() leandiff.Record {
			r := baseTheorem("A", "A.pres")
			r.Type = "OldAlias → Prop"
			return r
		}(),
		func() leandiff.Record {
			r := baseTheorem("A", "A.removed")
			return r
		}(),
		func() leandiff.Record {
			r := baseTheorem("A", "A.same")
			return r
		}(),
	}
	afterRecs := []leandiff.Record{
		func() leandiff.Record {
			r := baseDef("B", "B.f")
			r.CanonicalBodyHash = "cbody-def-v2"
			r.ExactBodyHash = "ebody-def-v2"
			return r
		}(),
		func() leandiff.Record {
			r := baseTheorem("B", "B.t")
			r.TypeUses = []string{"B.f"}
			return r
		}(),
		func() leandiff.Record {
			r := baseTheorem("A", "A.pres")
			r.Type = "NewType → Prop"
			return r
		}(),
		func() leandiff.Record {
			r := baseTheorem("A", "A.added")
			return r
		}(),
		func() leandiff.Record {
			r := baseTheorem("A", "A.same")
			return r
		}(),
	}

	render := func(bRecs, aRecs []leandiff.Record) (jsonBytes, textBytes []byte) {
		rep, err := leandiff.Compare(makeSnapshot("before", bRecs...), makeSnapshot("after", aRecs...))
		if err != nil {
			t.Fatalf("Compare: %v", err)
		}
		var jb, tb bytes.Buffer
		if err := leandiff.WriteJSON(&jb, rep); err != nil {
			t.Fatalf("WriteJSON: %v", err)
		}
		if err := leandiff.WriteText(&tb, rep); err != nil {
			t.Fatalf("WriteText: %v", err)
		}
		return jb.Bytes(), tb.Bytes()
	}

	wantJSON, wantText := render(beforeRecs, afterRecs)

	for seed := uint64(1); seed <= 10; seed++ {
		rng := rand.New(rand.NewPCG(seed, seed+100))
		bShuf := slices.Clone(beforeRecs)
		aShuf := slices.Clone(afterRecs)
		rng.Shuffle(len(bShuf), func(i, j int) { bShuf[i], bShuf[j] = bShuf[j], bShuf[i] })
		rng.Shuffle(len(aShuf), func(i, j int) { aShuf[i], aShuf[j] = aShuf[j], aShuf[i] })

		gotJSON, gotText := render(bShuf, aShuf)
		if !bytes.Equal(gotJSON, wantJSON) {
			t.Fatalf("seed %d: JSON output differed on shuffled inputs\ngot:\n%s\nwant:\n%s", seed, gotJSON, wantJSON)
		}
		if !bytes.Equal(gotText, wantText) {
			t.Fatalf("seed %d: text output differed on shuffled inputs\ngot:\n%s\nwant:\n%s", seed, gotText, wantText)
		}
	}
}

func TestFormatAutoDetection(t *testing.T) {
	nodeType := []environment.Node{{Kind: "const", Value: "Prop", Constant: "Prop"}}
	nodeBody := []environment.Node{{Kind: "lit", Value: "42"}}

	decl1 := environment.Declaration{
		Name: "M.f", Module: "M", Kind: "def", Type: "Nat",
		TypeExpr: nodeType, Body: nodeBody,
		TypeUses: []string{}, BodyUses: []string{}, Users: []string{}, Axioms: []string{},
	}
	decl2 := environment.Declaration{
		Name: "M.g", Module: "M", Kind: "theorem", Type: "Prop",
		TypeExpr: nodeType, Body: nodeBody,
		TypeUses: []string{"M.f"}, BodyUses: []string{}, Users: []string{}, Axioms: []string{"propext"},
	}

	insp1 := environment.Inspection{
		Name: "M.f", Module: "M", Kind: "def", Type: "Nat",
		TypeExpr: nodeType, CanonicalTypeHash: "ch-1", ExactTypeHash: "eh-1",
		TypeUses: []string{}, BodyUses: []string{}, TransitiveDeps: []string{}, TypeTransitiveDeps: []string{},
		Axioms: []string{},
	}
	insp2 := environment.Inspection{
		Name: "M.g", Module: "M", Kind: "theorem", Type: "Prop",
		TypeExpr: nodeType, CanonicalTypeHash: "ch-2", ExactTypeHash: "eh-2",
		TypeUses: []string{"M.f"}, BodyUses: []string{}, TransitiveDeps: []string{"M.f"}, TypeTransitiveDeps: []string{"M.f"},
		Axioms: []string{"propext"},
	}

	sum1 := environment.Summary{
		Name: "M.f", Module: "M", Kind: "def", Type: "Nat", Axioms: []string{},
	}
	sum2 := environment.Summary{
		Name: "M.g", Module: "M", Kind: "theorem", Type: "Prop", Axioms: []string{"propext"},
	}

	nativeSnap := makeSnapshot("native.json", baseDef("M", "M.f"), baseTheorem("M", "M.g"))

	mustJSON := func(v any) string {
		b, err := json.Marshal(v)
		if err != nil {
			t.Fatal(err)
		}
		return string(b)
	}
	mustJSONL := func(items ...any) string {
		var lines []string
		for _, item := range items {
			lines = append(lines, mustJSON(item))
		}
		return strings.Join(lines, "\n") + "\n"
	}

	tests := []struct {
		name         string
		input        string
		wantFormat   leandiff.Format
		wantCount    int
		wantHasKind  bool
		wantHasHash  bool
		wantHasBody  bool
		wantHasDeps  bool
		wantHasAxiom bool
	}{
		{
			name:         "native_envelope",
			input:        mustJSON(nativeSnap),
			wantFormat:   leandiff.FormatSnapshot,
			wantCount:    2,
			wantHasKind:  true,
			wantHasHash:  true,
			wantHasBody:  true,
			wantHasDeps:  true,
			wantHasAxiom: true,
		},
		{
			name:         "declaration_json_array",
			input:        mustJSON([]environment.Declaration{decl1, decl2}),
			wantFormat:   leandiff.FormatDeclaration,
			wantCount:    2,
			wantHasKind:  true,
			wantHasHash:  true,
			wantHasBody:  true,
			wantHasDeps:  true,
			wantHasAxiom: true,
		},
		{
			name:         "declaration_jsonl",
			input:        mustJSONL(decl1, decl2),
			wantFormat:   leandiff.FormatDeclaration,
			wantCount:    2,
			wantHasKind:  true,
			wantHasHash:  true,
			wantHasBody:  true,
			wantHasDeps:  true,
			wantHasAxiom: true,
		},
		{
			name:         "inspection_json_array",
			input:        mustJSON([]environment.Inspection{insp1, insp2}),
			wantFormat:   leandiff.FormatInspection,
			wantCount:    2,
			wantHasKind:  true,
			wantHasHash:  true,
			wantHasBody:  false,
			wantHasDeps:  true,
			wantHasAxiom: true,
		},
		{
			name:         "inspection_jsonl",
			input:        mustJSONL(insp1, insp2),
			wantFormat:   leandiff.FormatInspection,
			wantCount:    2,
			wantHasKind:  true,
			wantHasHash:  true,
			wantHasBody:  false,
			wantHasDeps:  true,
			wantHasAxiom: true,
		},
		{
			name:         "summary_json_array",
			input:        mustJSON([]environment.Summary{sum1, sum2}),
			wantFormat:   leandiff.FormatSummary,
			wantCount:    2,
			wantHasKind:  true,
			wantHasHash:  false,
			wantHasBody:  false,
			wantHasDeps:  false,
			wantHasAxiom: true,
		},
		{
			name:         "summary_jsonl",
			input:        mustJSONL(sum1, sum2),
			wantFormat:   leandiff.FormatSummary,
			wantCount:    2,
			wantHasKind:  true,
			wantHasHash:  false,
			wantHasBody:  false,
			wantHasDeps:  false,
			wantHasAxiom: true,
		},
		{
			name: "tuple6_jsonl",
			input: `["M","M.f","Nat","ch-1","eh-1","sha-1"]` + "\n" +
				`["M","M.g","Prop","ch-2","eh-2","sha-1"]` + "\n",
			wantFormat:   leandiff.FormatTuple6,
			wantCount:    2,
			wantHasKind:  false,
			wantHasHash:  true,
			wantHasBody:  false,
			wantHasDeps:  false,
			wantHasAxiom: false,
		},
		{
			name:         "tuple6_single_row",
			input:        `["M","M.f","Nat","ch-1","eh-1","sha-1"]`,
			wantFormat:   leandiff.FormatTuple6,
			wantCount:    1,
			wantHasKind:  false,
			wantHasHash:  true,
			wantHasBody:  false,
			wantHasDeps:  false,
			wantHasAxiom: false,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			snap, err := leandiff.Parse(strings.NewReader(tc.input), tc.name)
			if err != nil {
				t.Fatalf("Parse(%s): %v", tc.name, err)
			}
			if snap.Format != tc.wantFormat {
				t.Errorf("Format = %q, want %q", snap.Format, tc.wantFormat)
			}
			if len(snap.Records) != tc.wantCount {
				t.Errorf("len(Records) = %d, want %d", len(snap.Records), tc.wantCount)
			}
			if snap.Capabilities.HasKind != tc.wantHasKind {
				t.Errorf("HasKind = %t, want %t", snap.Capabilities.HasKind, tc.wantHasKind)
			}
			if snap.Capabilities.HasTypeHashes != tc.wantHasHash {
				t.Errorf("HasTypeHashes = %t, want %t", snap.Capabilities.HasTypeHashes, tc.wantHasHash)
			}
			if snap.Capabilities.HasBody != tc.wantHasBody {
				t.Errorf("HasBody = %t, want %t", snap.Capabilities.HasBody, tc.wantHasBody)
			}
			if snap.Capabilities.HasDependencies != tc.wantHasDeps {
				t.Errorf("HasDependencies = %t, want %t", snap.Capabilities.HasDependencies, tc.wantHasDeps)
			}
			if snap.Capabilities.HasAxioms != tc.wantHasAxiom {
				t.Errorf("HasAxioms = %t, want %t", snap.Capabilities.HasAxioms, tc.wantHasAxiom)
			}

			// Declaration format must compute both type and body hashes in Go.
			if tc.wantFormat == leandiff.FormatDeclaration {
				rec, ok := snap.Record(leandiff.Key{Module: "M", Name: "M.f"})
				if !ok {
					t.Fatalf("missing M:M.f record")
				}
				if rec.CanonicalTypeHash == "" || rec.ExactTypeHash == "" {
					t.Errorf("expected Go-computed type hashes, got canon=%q exact=%q", rec.CanonicalTypeHash, rec.ExactTypeHash)
				}
				if rec.CanonicalBodyHash == "" || rec.ExactBodyHash == "" {
					t.Errorf("expected Go-computed body hashes, got canon=%q exact=%q", rec.CanonicalBodyHash, rec.ExactBodyHash)
				}
			}
		})
	}
}

func TestParseRejectsMalformedAndDuplicateInputs(t *testing.T) {
	tests := []struct {
		name  string
		input string
	}{
		{name: "empty", input: "   \n\t  "},
		{name: "invalid_json", input: "{not valid json"},
		{name: "scalar_json", input: `"hello"`},
		{name: "unsupported_schema", input: `{"schema":"other/v9","records":[]}`},
		{name: "tuple6_wrong_length", input: `["M","M.f","Nat","ch","eh"]`},
		{name: "tuple6_non_string", input: `["M","M.f","Nat","ch","eh",123]`},
		{name: "tuple6_empty_name", input: `["M","","Nat","ch","eh","sha"]`},
		{name: "tuple6_duplicate_key", input: "[\"M\",\"M.f\",\"Nat\",\"c\",\"e\",\"s\"]\n[\"M\",\"M.f\",\"Nat\",\"c\",\"e\",\"s\"]\n"},
		{name: "object_missing_module", input: `{"name":"M.f","kind":"def","type":"Nat","axioms":[]}`},
		{name: "object_unrecognized", input: `{"module":"M","name":"M.f","foo":"bar"}`},
		{name: "object_duplicate_key", input: `[{"module":"M","name":"M.f","kind":"def","type":"Nat","axioms":[]},{"module":"M","name":"M.f","kind":"def","type":"Nat","axioms":[]}]`},
		{name: "mixed_jsonl_kinds", input: "[\"M\",\"M.f\",\"Nat\",\"c\",\"e\",\"s\"]\n{\"module\":\"M\",\"name\":\"M.g\",\"kind\":\"def\",\"type\":\"Nat\",\"axioms\":[]}\n"},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if snap, err := leandiff.Parse(strings.NewReader(tc.input), tc.name); err == nil {
				t.Fatalf("Parse(%s) succeeded unexpectedly: format=%s records=%d", tc.name, snap.Format, len(snap.Records))
			}
		})
	}

	t.Run("nil_reader", func(t *testing.T) {
		if _, err := leandiff.Parse(nil, "nil"); err == nil {
			t.Fatalf("Parse(nil) succeeded unexpectedly")
		}
	})

	t.Run("compare_duplicate_key_direct", func(t *testing.T) {
		dup := makeSnapshot("dup", baseDef("M", "M.f"), baseDef("M", "M.f"))
		if _, err := leandiff.Compare(dup, makeSnapshot("ok")); err == nil {
			t.Fatalf("Compare accepted duplicate key in before snapshot")
		}
	})
}

func TestLiveLean437CaptureAndCompare(t *testing.T) {
	if os.Getenv("GOLEAN_TEST_RELEASE") != "v4.37.1" {
		t.Skip("set GOLEAN_TEST_RELEASE=v4.37.1")
	}

	if !hasLean437(t) {
		t.Fatal("Lean 4.37.1 (elan/lake) not installed")
	}

	const leanToolchain = "leanprover/lean4:v4.37.1\n"
	const lakefile = "name = \"demo\"\ndefaultTargets = [\"Demo\"]\n\n[[lean_lib]]\nname = \"Demo\"\n"

	const v1Src = `namespace Demo

def f (x : Nat) : Nat := x + 1

def g (x : Nat) : Nat := f x

theorem t_direct (x : Nat) : f x = f x := rfl

theorem t_trans (x : Nat) : g x = g x := rfl

theorem t_proof (x : Nat) : x + 0 = x := Nat.add_zero x

theorem t_axiom (x : Nat) : x = x := rfl

end Demo
`

	const v2Src = `namespace Demo

def f (x : Nat) : Nat := x + 2

def g (x : Nat) : Nat := f x

theorem t_direct (x : Nat) : f x = f x := rfl

theorem t_trans (x : Nat) : g x = g x := rfl

theorem t_proof (x : Nat) : x + 0 = x := by simp

axiom customAx : ∀ x : Nat, x = x

theorem t_axiom (x : Nat) : x = x := customAx x

end Demo
`

	v1Dir := filepath.Join(t.TempDir(), "v1")
	v2Dir := filepath.Join(t.TempDir(), "v2")
	buildLeanProject(t, v1Dir, leanToolchain, lakefile, v1Src)
	buildLeanProject(t, v2Dir, leanToolchain, lakefile, v2Src)

	ctx := t.Context()
	before, err := leandiff.Capture(ctx, v1Dir, []string{"Demo"})
	if err != nil {
		t.Fatalf("Capture(v1): %v", err)
	}
	after, err := leandiff.Capture(ctx, v2Dir, []string{"Demo"})
	if err != nil {
		t.Fatalf("Capture(v2): %v", err)
	}

	rep, err := leandiff.Compare(before, after)
	if err != nil {
		t.Fatalf("Compare: %v", err)
	}

	// 1. Demo.f body changed (x + 1 -> x + 2) with identical type.
	df := findDecl(t, rep, "Demo", "Demo.f")
	if !df.HasCategory(leandiff.CategoryDefinitionBodyChange) {
		t.Errorf("Demo.f categories = %v, want definition_body_change", df.Categories)
	}
	if df.BeforeCanonicalTypeHash != df.AfterCanonicalTypeHash {
		t.Errorf("Demo.f type hash changed unexpectedly")
	}

	// 2. Direct changed definition behind identical theorem type.
	dDirect := findDecl(t, rep, "Demo", "Demo.t_direct")
	if !dDirect.HasCategory(leandiff.CategoryChangedDefinitionBehindTheorem) {
		t.Errorf("Demo.t_direct categories = %v, want changed_definition_behind_theorem", dDirect.Categories)
	}
	if dDirect.TypeTextChanged {
		t.Errorf("Demo.t_direct TypeTextChanged = true, want false")
	}
	if dDirect.BeforeCanonicalTypeHash != dDirect.AfterCanonicalTypeHash || dDirect.BeforeExactTypeHash != dDirect.AfterExactTypeHash {
		t.Errorf("Demo.t_direct type hashes should be identical")
	}
	if !slices.Contains(dDirect.ChangedDeps, "Demo.f") || !slices.Contains(dDirect.ChangedTypeDeps, "Demo.f") {
		t.Errorf("Demo.t_direct changed deps = %v / type=%v, want Demo.f", dDirect.ChangedDeps, dDirect.ChangedTypeDeps)
	}

	// 3. Transitive changed definition behind identical theorem type (t_trans -> g -> f).
	dTrans := findDecl(t, rep, "Demo", "Demo.t_trans")
	if !dTrans.HasCategory(leandiff.CategoryChangedDefinitionBehindTheorem) {
		t.Errorf("Demo.t_trans categories = %v, want changed_definition_behind_theorem", dTrans.Categories)
	}
	if dTrans.TypeTextChanged {
		t.Errorf("Demo.t_trans TypeTextChanged = true, want false")
	}
	if !slices.Contains(dTrans.ChangedDeps, "Demo.f") || !slices.Contains(dTrans.ChangedTypeDeps, "Demo.f") {
		t.Errorf("Demo.t_trans changed deps = %v / type=%v, want Demo.f", dTrans.ChangedDeps, dTrans.ChangedTypeDeps)
	}

	// 4. Proof-body change on Demo.t_proof (Nat.add_zero x -> by simp).
	dProof := findDecl(t, rep, "Demo", "Demo.t_proof")
	if !dProof.HasCategory(leandiff.CategoryProofBodyChange) {
		t.Errorf("Demo.t_proof categories = %v, want proof_body_change", dProof.Categories)
	}
	if dProof.BeforeCanonicalTypeHash != dProof.AfterCanonicalTypeHash {
		t.Errorf("Demo.t_proof type hash changed unexpectedly")
	}

	// 5. Added custom axiom and Demo.t_axiom now depends on it.
	dCustomAx := findDecl(t, rep, "Demo", "Demo.customAx")
	if !dCustomAx.HasCategory(leandiff.CategoryAdded) {
		t.Errorf("Demo.customAx categories = %v, want added", dCustomAx.Categories)
	}
	dAxiom := findDecl(t, rep, "Demo", "Demo.t_axiom")
	if !dAxiom.HasCategory(leandiff.CategoryAxiomAdded) {
		t.Errorf("Demo.t_axiom categories = %v, want axiom_added", dAxiom.Categories)
	}
	if !slices.Contains(dAxiom.AddedAxioms, "Demo.customAx") {
		t.Errorf("Demo.t_axiom AddedAxioms = %v, want Demo.customAx", dAxiom.AddedAxioms)
	}

	// 6. Round-trip captured snapshots through JSON envelope and re-compare.
	bJSON, err := json.Marshal(before)
	if err != nil {
		t.Fatalf("marshal before: %v", err)
	}
	aJSON, err := json.Marshal(after)
	if err != nil {
		t.Fatalf("marshal after: %v", err)
	}
	bParsed, err := leandiff.Parse(bytes.NewReader(bJSON), "v1.json")
	if err != nil {
		t.Fatalf("parse before: %v", err)
	}
	aParsed, err := leandiff.Parse(bytes.NewReader(aJSON), "v2.json")
	if err != nil {
		t.Fatalf("parse after: %v", err)
	}
	repRT, err := leandiff.Compare(bParsed, aParsed)
	if err != nil {
		t.Fatalf("Compare(round-trip): %v", err)
	}
	var j1, j2 bytes.Buffer
	if err := leandiff.WriteJSON(&j1, rep); err != nil {
		t.Fatal(err)
	}
	if err := leandiff.WriteJSON(&j2, repRT); err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(j1.Bytes(), j2.Bytes()) {
		t.Errorf("round-trip JSON report differed from in-memory Capture report")
	}
}

func hasLean437(t *testing.T) bool {
	t.Helper()
	if _, err := exec.LookPath("lake"); err != nil {
		return false
	}
	elanPath, err := exec.LookPath("elan")
	if err != nil {
		return false
	}
	out, err := exec.CommandContext(t.Context(), elanPath, "toolchain", "list").CombinedOutput()
	if err != nil {
		return false
	}
	return strings.Contains(string(out), "leanprover/lean4:v4.37.1")
}

func buildLeanProject(t *testing.T, dir, toolchainContent, lakefileContent, demoLean string) {
	t.Helper()
	if err := os.MkdirAll(dir, 0o755); err != nil {
		t.Fatal(err)
	}
	files := map[string]string{
		"lean-toolchain": toolchainContent,
		"lakefile.toml":  lakefileContent,
		"Demo.lean":      demoLean,
	}
	for name, content := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	cmd := exec.CommandContext(context.Background(), "lake", "build")
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("lake build in %s failed: %v\n%s", dir, err, out)
	}
}

func TestPerRecordPresenceMixedSnapshot(t *testing.T) {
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

	mixedForward := "[" + rowOne + "," + rowTwo + "]"
	mixedReversed := "[" + rowTwo + "," + rowOne + "]"
	mixedJSONL := strings.ReplaceAll(rowTwo, "\n", " ") + "\n" + strings.ReplaceAll(rowOne, "\n", " ") + "\n"

	checkMixed := func(t *testing.T, snap *leandiff.Snapshot) (*leandiff.Report, []byte, []byte) {
		t.Helper()
		rep, err := leandiff.Compare(snap, snap)
		if err != nil {
			t.Fatalf("Compare: %v", err)
		}
		if rep.Complete || rep.Status != leandiff.StatusIncomplete {
			t.Fatalf("got Complete=%t Status=%q, want Complete=false Status=%q", rep.Complete, rep.Status, leandiff.StatusIncomplete)
		}
		if rep.HasFindings() {
			t.Errorf("HasFindings() = true, want false")
		}
		if !rep.HasStrictFindings() {
			t.Errorf("HasStrictFindings() = false, want true")
		}
		if rep.Summary.ComparedCount != 2 || rep.Summary.VerifiedUnchangedCount != 1 {
			t.Errorf("summary compared=%d verified_unchanged=%d, want (2, 1)",
				rep.Summary.ComparedCount, rep.Summary.VerifiedUnchangedCount)
		}
		if rep.Summary.Categories[leandiff.CategoryUnknownCoverage] != 1 {
			t.Errorf("unknown_coverage = %d, want 1", rep.Summary.Categories[leandiff.CategoryUnknownCoverage])
		}
		if len(rep.Declarations) != 1 {
			t.Fatalf("len(Declarations) = %d, want 1 (only M:one should be unverified)", len(rep.Declarations))
		}
		d := findDecl(t, rep, "M", "one")
		if !slices.Equal(d.Categories, []leandiff.Category{leandiff.CategoryUnknownCoverage}) {
			t.Errorf("M:one categories = %v, want [unknown_coverage]", d.Categories)
		}
		wantMissing := []string{"axioms", "dependencies", "trust_flags"}
		if !slices.Equal(d.UnavailableEvidence, wantMissing) {
			t.Errorf("M:one UnavailableEvidence = %v, want %v", d.UnavailableEvidence, wantMissing)
		}
		if !slices.Equal(rep.UnavailableEvidence, wantMissing) {
			t.Errorf("report UnavailableEvidence = %v, want %v", rep.UnavailableEvidence, wantMissing)
		}
		var jb, tb bytes.Buffer
		if err := leandiff.WriteJSON(&jb, rep); err != nil {
			t.Fatalf("WriteJSON: %v", err)
		}
		if err := leandiff.WriteText(&tb, rep); err != nil {
			t.Fatalf("WriteText: %v", err)
		}
		return rep, jb.Bytes(), tb.Bytes()
	}

	sFwd, err := leandiff.Parse(strings.NewReader(mixedForward), "mixed.json")
	if err != nil {
		t.Fatalf("Parse(forward): %v", err)
	}
	_, wantJSON, wantText := checkMixed(t, sFwd)

	t.Run("shuffled_row_order_byte_identical", func(t *testing.T) {
		for _, tc := range []struct {
			name string
			raw  string
		}{
			{"reversed_array", mixedReversed},
			{"reversed_jsonl", mixedJSONL},
		} {
			t.Run(tc.name, func(t *testing.T) {
				s, err := leandiff.Parse(strings.NewReader(tc.raw), "mixed.json")
				if err != nil {
					t.Fatalf("Parse(%s): %v", tc.name, err)
				}
				_, gotJSON, gotText := checkMixed(t, s)
				if !bytes.Equal(gotJSON, wantJSON) {
					t.Errorf("JSON output differed for %s\ngot:\n%s\nwant:\n%s", tc.name, gotJSON, wantJSON)
				}
				if !bytes.Equal(gotText, wantText) {
					t.Errorf("text output differed for %s\ngot:\n%s\nwant:\n%s", tc.name, gotText, wantText)
				}
			})
		}
	})

	t.Run("detects_semantic_change_on_complete_row_despite_partial_sibling", func(t *testing.T) {
		rowTwoWithSorry := strings.Replace(rowTwo, `"axioms": []`, `"axioms": ["sorryAx"]`, 1)
		sAfter, err := leandiff.Parse(strings.NewReader("["+rowOne+","+rowTwoWithSorry+"]"), "mixed-after.json")
		if err != nil {
			t.Fatalf("Parse(after): %v", err)
		}
		rep, err := leandiff.Compare(sFwd, sAfter)
		if err != nil {
			t.Fatalf("Compare: %v", err)
		}
		if rep.Complete || !rep.HasFindings() || !rep.HasStrictFindings() {
			t.Fatalf("unexpected status: complete=%t findings=%t strict=%t", rep.Complete, rep.HasFindings(), rep.HasStrictFindings())
		}
		dOne := findDecl(t, rep, "M", "one")
		if !dOne.HasCategory(leandiff.CategoryUnknownCoverage) {
			t.Errorf("M:one categories = %v, want unknown_coverage", dOne.Categories)
		}
		dTwo := findDecl(t, rep, "M", "two")
		if !dTwo.HasCategory(leandiff.CategoryAxiomAdded) || !slices.Equal(dTwo.AddedAxioms, []string{"sorryAx"}) {
			t.Errorf("M:two categories=%v addedAxioms=%v, want axiom_added [sorryAx]", dTwo.Categories, dTwo.AddedAxioms)
		}
	})

	t.Run("mixed_json_fixture", func(t *testing.T) {
		fixturePath := filepath.Join("..", "..", "testdata", "leandiff", "mixed.json")
		snap, err := leandiff.LoadFile(fixturePath)
		if err != nil {
			t.Fatalf("LoadFile(%s): %v", fixturePath, err)
		}
		checkMixed(t, snap)
	})
}

func TestPerRecordPresenceOmittedVsEmptyAndNull(t *testing.T) {
	base := `"module":"M","name":"f","kind":"def","type":"Nat",` +
		`"canonicalTypeHash":"ct","exactTypeHash":"et",` +
		`"canonicalBodyHash":"cb","exactBodyHash":"eb"`

	tests := []struct {
		name         string
		extra        string
		wantComplete bool
		wantMissing  []string
		checkPres    func(t *testing.T, p *leandiff.RecordPresence)
	}{
		{
			name:         "explicit_empty_arrays_and_false_flags_complete",
			extra:        `,"axioms":[],"typeUses":[],"unsafe":false`,
			wantComplete: true,
			checkPres: func(t *testing.T, p *leandiff.RecordPresence) {
				if !p.Axioms || !p.Dependencies || !p.TrustFlags {
					t.Errorf("got presence %+v, want Axioms/Dependencies/TrustFlags all true", *p)
				}
			},
		},
		{
			name:         "explicit_empty_bodyUses_and_empty_implementedBy_complete",
			extra:        `,"axioms":[],"bodyUses":[],"implementedBy":""`,
			wantComplete: true,
			checkPres: func(t *testing.T, p *leandiff.RecordPresence) {
				if !p.Axioms || !p.Dependencies || !p.TrustFlags {
					t.Errorf("got presence %+v, want Axioms/Dependencies/TrustFlags all true", *p)
				}
			},
		},
		{
			name:         "explicit_empty_transitiveDeps_and_extern_false_complete",
			extra:        `,"axioms":[],"transitiveDeps":[],"extern":false`,
			wantComplete: true,
			checkPres: func(t *testing.T, p *leandiff.RecordPresence) {
				if !p.Axioms || !p.Dependencies || !p.TrustFlags {
					t.Errorf("got presence %+v, want Axioms/Dependencies/TrustFlags all true", *p)
				}
			},
		},
		{
			name:         "omitted_axioms_deps_trust_incomplete",
			extra:        ``,
			wantComplete: false,
			wantMissing:  []string{"axioms", "dependencies", "trust_flags"},
			checkPres: func(t *testing.T, p *leandiff.RecordPresence) {
				if p.Axioms || p.Dependencies || p.TrustFlags {
					t.Errorf("got presence %+v, want Axioms/Dependencies/TrustFlags all false", *p)
				}
			},
		},
		{
			name:         "null_axioms_deps_implementedBy_incomplete",
			extra:        `,"axioms":null,"typeUses":null,"bodyUses":null,"implementedBy":null`,
			wantComplete: false,
			wantMissing:  []string{"axioms", "dependencies", "trust_flags"},
			checkPres: func(t *testing.T, p *leandiff.RecordPresence) {
				if p.Axioms || p.Dependencies || p.TrustFlags {
					t.Errorf("got presence %+v, want Axioms/Dependencies/TrustFlags all false", *p)
				}
			},
		},
		{
			name:         "only_axioms_omitted",
			extra:        `,"typeUses":[],"unsafe":false`,
			wantComplete: false,
			wantMissing:  []string{"axioms"},
		},
		{
			name:         "only_deps_omitted",
			extra:        `,"axioms":[],"unsafe":false`,
			wantComplete: false,
			wantMissing:  []string{"dependencies"},
		},
		{
			name:         "only_trust_flags_omitted",
			extra:        `,"axioms":[],"typeUses":[]`,
			wantComplete: false,
			wantMissing:  []string{"trust_flags"},
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			raw := `[{` + base + tc.extra + `}]`
			snap, err := leandiff.Parse(strings.NewReader(raw), tc.name+".json")
			if err != nil {
				t.Fatalf("Parse: %v", err)
			}
			if len(snap.Records) != 1 || snap.Records[0].Presence == nil {
				t.Fatalf("expected 1 record with non-nil Presence, got %+v", snap.Records)
			}
			if tc.checkPres != nil {
				tc.checkPres(t, snap.Records[0].Presence)
			}
			rep, err := leandiff.Compare(snap, snap)
			if err != nil {
				t.Fatalf("Compare: %v", err)
			}
			if rep.Complete != tc.wantComplete {
				t.Errorf("Complete = %t, want %t (unavailable=%v)", rep.Complete, tc.wantComplete, rep.UnavailableEvidence)
			}
			if tc.wantComplete {
				if rep.Summary.VerifiedUnchangedCount != 1 || rep.HasStrictFindings() {
					t.Errorf("want verified_unchanged=1 strict=false, got verified=%d strict=%t",
						rep.Summary.VerifiedUnchangedCount, rep.HasStrictFindings())
				}
				return
			}
			if rep.Status != leandiff.StatusIncomplete || !rep.HasStrictFindings() {
				t.Errorf("want incomplete + strict findings, got status=%q strict=%t", rep.Status, rep.HasStrictFindings())
			}
			if rep.Summary.VerifiedUnchangedCount != 0 {
				t.Errorf("VerifiedUnchangedCount = %d, want 0", rep.Summary.VerifiedUnchangedCount)
			}
			d := findDecl(t, rep, "M", "f")
			if !slices.Equal(d.UnavailableEvidence, tc.wantMissing) {
				t.Errorf("UnavailableEvidence = %v, want %v", d.UnavailableEvidence, tc.wantMissing)
			}
		})
	}
}

func TestSnapshotV1RoundTripPreservesPresence(t *testing.T) {
	t.Run("mixed_snapshot_round_trip", func(t *testing.T) {
		const rawMixed = `[
			{
				"module": "M", "name": "one", "kind": "def", "type": "Nat",
				"canonicalTypeHash": "ct1", "exactTypeHash": "et1",
				"canonicalBodyHash": "cb1", "exactBodyHash": "eb1"
			},
			{
				"module": "M", "name": "two", "kind": "def", "type": "Nat",
				"canonicalTypeHash": "ct2", "exactTypeHash": "et2",
				"canonicalBodyHash": "cb2", "exactBodyHash": "eb2",
				"axioms": [], "typeUses": [], "bodyUses": [],
				"unsafe": false, "extern": false, "implementedBy": null
			}
		]`
		orig, err := leandiff.Parse(strings.NewReader(rawMixed), "mixed.json")
		if err != nil {
			t.Fatalf("Parse: %v", err)
		}
		encoded, err := json.Marshal(orig)
		if err != nil {
			t.Fatalf("json.Marshal: %v", err)
		}
		rt, err := leandiff.Parse(bytes.NewReader(encoded), "roundtrip.json")
		if err != nil {
			t.Fatalf("Parse(roundtrip): %v", err)
		}
		if rt.Schema != leandiff.SnapshotSchema {
			t.Fatalf("Schema = %q, want %q", rt.Schema, leandiff.SnapshotSchema)
		}

		repOrig, err := leandiff.Compare(orig, orig)
		if err != nil {
			t.Fatalf("Compare(orig): %v", err)
		}
		repRT, err := leandiff.Compare(rt, rt)
		if err != nil {
			t.Fatalf("Compare(rt): %v", err)
		}
		var jOrig, jRT, tOrig, tRT bytes.Buffer
		if err := leandiff.WriteJSON(&jOrig, repOrig); err != nil {
			t.Fatal(err)
		}
		if err := leandiff.WriteJSON(&jRT, repRT); err != nil {
			t.Fatal(err)
		}
		if err := leandiff.WriteText(&tOrig, repOrig); err != nil {
			t.Fatal(err)
		}
		if err := leandiff.WriteText(&tRT, repRT); err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(jOrig.Bytes(), jRT.Bytes()) {
			t.Errorf("round-trip JSON report differed:\ngot:\n%s\nwant:\n%s", jRT.String(), jOrig.String())
		}
		if !bytes.Equal(tOrig.Bytes(), tRT.Bytes()) {
			t.Errorf("round-trip text report differed:\ngot:\n%s\nwant:\n%s", tRT.String(), tOrig.String())
		}
	})

	t.Run("complete_empty_arrays_round_trip", func(t *testing.T) {
		const rawComplete = `[{
			"module": "M", "name": "two", "kind": "def", "type": "Nat",
			"canonicalTypeHash": "ct2", "exactTypeHash": "et2",
			"canonicalBodyHash": "cb2", "exactBodyHash": "eb2",
			"axioms": [], "typeUses": [], "bodyUses": [],
			"unsafe": false, "extern": false, "implementedBy": null
		}]`
		orig, err := leandiff.Parse(strings.NewReader(rawComplete), "complete.json")
		if err != nil {
			t.Fatalf("Parse: %v", err)
		}
		encoded, err := json.Marshal(orig)
		if err != nil {
			t.Fatalf("json.Marshal: %v", err)
		}
		rt, err := leandiff.Parse(bytes.NewReader(encoded), "roundtrip.json")
		if err != nil {
			t.Fatalf("Parse(roundtrip): %v", err)
		}
		rep, err := leandiff.Compare(rt, rt)
		if err != nil {
			t.Fatalf("Compare(rt): %v", err)
		}
		if !rep.Complete || rep.Status != leandiff.StatusComplete || rep.Summary.VerifiedUnchangedCount != 1 {
			t.Fatalf("expected complete round-trip with verified_unchanged=1, got complete=%t status=%q verified=%d unavailable=%v",
				rep.Complete, rep.Status, rep.Summary.VerifiedUnchangedCount, rep.UnavailableEvidence)
		}
	})

	t.Run("native_envelope_without_capabilities_infers_per_record_presence", func(t *testing.T) {
		const rawEnv = `{
			"schema": "golean.leandiff.snapshot/v1",
			"records": [
				{
					"module": "M", "name": "one", "kind": "def", "type": "Nat",
					"canonicalTypeHash": "ct1", "exactTypeHash": "et1",
					"canonicalBodyHash": "cb1", "exactBodyHash": "eb1"
				},
				{
					"module": "M", "name": "two", "kind": "def", "type": "Nat",
					"canonicalTypeHash": "ct2", "exactTypeHash": "et2",
					"canonicalBodyHash": "cb2", "exactBodyHash": "eb2",
					"axioms": [], "typeUses": [], "bodyUses": [],
					"unsafe": false, "extern": false, "implementedBy": null
				}
			]
		}`
		snap, err := leandiff.Parse(strings.NewReader(rawEnv), "env.json")
		if err != nil {
			t.Fatalf("Parse: %v", err)
		}
		rep, err := leandiff.Compare(snap, snap)
		if err != nil {
			t.Fatalf("Compare: %v", err)
		}
		if rep.Complete || rep.Status != leandiff.StatusIncomplete || rep.Summary.VerifiedUnchangedCount != 1 {
			t.Fatalf("got complete=%t status=%q verified=%d, want false/incomplete/1",
				rep.Complete, rep.Status, rep.Summary.VerifiedUnchangedCount)
		}
		d := findDecl(t, rep, "M", "one")
		wantMissing := []string{"axioms", "dependencies", "trust_flags"}
		if !slices.Equal(d.UnavailableEvidence, wantMissing) {
			t.Errorf("M:one UnavailableEvidence = %v, want %v", d.UnavailableEvidence, wantMissing)
		}
	})
}
