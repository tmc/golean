package leandiff

import (
	"cmp"
	"encoding/json"
	"fmt"
	"io"
	"slices"
	"strings"

	"github.com/tmc/golean/exp/internal/axioms"
)

// ReportSchema identifies the JSON report schema emitted by [Compare] and [WriteJSON].
const ReportSchema = "golean.leandiff/v1"

// Status summarizes whether semantic diff coverage was complete.
type Status string

const (
	StatusComplete   Status = "complete"
	StatusIncomplete Status = "incomplete"
)

// Category classifies one observed or unverifiable change on a declaration.
type Category string

const (
	CategoryAdded                          Category = "added"
	CategoryRemoved                        Category = "removed"
	CategoryKindChanged                    Category = "kind_changed"
	CategoryStructuralTypeChange           Category = "structural_type_change"
	CategoryAlphaMetadataTypeChange        Category = "alpha_metadata_type_change"
	CategoryPresentationOnly               Category = "presentation_only"
	CategoryChangedDefinitionBehindTheorem Category = "changed_definition_behind_theorem"
	CategoryProofBodyChange                Category = "proof_body_change"
	CategoryDefinitionBodyChange           Category = "definition_body_change"
	CategoryAxiomAdded                     Category = "axiom_added"
	CategoryAxiomRemoved                   Category = "axiom_removed"
	CategoryTrustFlagChange                Category = "trust_flag_change"
	CategoryUnknownCoverage                Category = "unknown_coverage"
)

var categoryOrder = []Category{
	CategoryAdded,
	CategoryRemoved,
	CategoryKindChanged,
	CategoryStructuralTypeChange,
	CategoryAlphaMetadataTypeChange,
	CategoryChangedDefinitionBehindTheorem,
	CategoryDefinitionBodyChange,
	CategoryProofBodyChange,
	CategoryAxiomAdded,
	CategoryAxiomRemoved,
	CategoryTrustFlagChange,
	CategoryPresentationOnly,
	CategoryUnknownCoverage,
}

func categoryRank(c Category) int {
	for i, known := range categoryOrder {
		if known == c {
			return i
		}
	}
	return len(categoryOrder)
}

// SnapshotMeta summarizes one input snapshot in a [Report].
type SnapshotMeta struct {
	Source       string       `json:"source,omitempty"`
	Format       Format       `json:"format,omitempty"`
	Declarations int          `json:"declarations"`
	Capabilities Capabilities `json:"capabilities"`
	Limitations  []string     `json:"limitations,omitempty"`
}

// Summary aggregates exact declaration and category counts across a [Report].
type Summary struct {
	BeforeCount            int              `json:"beforeCount"`
	AfterCount             int              `json:"afterCount"`
	ComparedCount          int              `json:"comparedCount"`
	ChangedCount           int              `json:"changedCount"`
	NoObservedChangeCount  int              `json:"noObservedChangeCount"`
	VerifiedUnchangedCount int              `json:"verifiedUnchangedCount"`
	Categories             map[Category]int `json:"categories"`
}

// ModuleDiff aggregates exact counts for a single Lean module.
type ModuleDiff struct {
	Module                 string           `json:"module"`
	BeforeCount            int              `json:"beforeCount"`
	AfterCount             int              `json:"afterCount"`
	ComparedCount          int              `json:"comparedCount"`
	ChangedCount           int              `json:"changedCount"`
	NoObservedChangeCount  int              `json:"noObservedChangeCount"`
	VerifiedUnchangedCount int              `json:"verifiedUnchangedCount"`
	Categories             map[Category]int `json:"categories"`
	BuildSHA256Changed     bool             `json:"buildSHA256Changed,omitempty"`
}

// DeclDiff records every classified change and coverage gap for one declaration.
type DeclDiff struct {
	Module                  string     `json:"module"`
	Name                    string     `json:"name"`
	Categories              []Category `json:"categories"`
	BeforeKind              string     `json:"beforeKind,omitempty"`
	AfterKind               string     `json:"afterKind,omitempty"`
	BeforeType              string     `json:"beforeType,omitempty"`
	AfterType               string     `json:"afterType,omitempty"`
	TypeTextChanged         bool       `json:"typeTextChanged,omitempty"`
	BeforeCanonicalTypeHash string     `json:"beforeCanonicalTypeHash,omitempty"`
	AfterCanonicalTypeHash  string     `json:"afterCanonicalTypeHash,omitempty"`
	BeforeExactTypeHash     string     `json:"beforeExactTypeHash,omitempty"`
	AfterExactTypeHash      string     `json:"afterExactTypeHash,omitempty"`
	BeforeCanonicalBodyHash string     `json:"beforeCanonicalBodyHash,omitempty"`
	AfterCanonicalBodyHash  string     `json:"afterCanonicalBodyHash,omitempty"`
	BeforeExactBodyHash     string     `json:"beforeExactBodyHash,omitempty"`
	AfterExactBodyHash      string     `json:"afterExactBodyHash,omitempty"`
	ChangedDeps             []string   `json:"changedDeps,omitempty"`
	ChangedTypeDeps         []string   `json:"changedTypeDeps,omitempty"`
	ChangedProofDeps        []string   `json:"changedProofDeps,omitempty"`
	AddedAxioms             []string   `json:"addedAxioms,omitempty"`
	RemovedAxioms           []string   `json:"removedAxioms,omitempty"`
	TrustChanges            []string   `json:"trustChanges,omitempty"`
	UnverifiedDeps          []string   `json:"unverifiedDeps,omitempty"`
	UnavailableEvidence     []string   `json:"unavailableEvidence,omitempty"`
	Notes                   []string   `json:"notes,omitempty"`
}

// HasCategory reports whether d carries category c.
func (d DeclDiff) HasCategory(c Category) bool {
	return slices.Contains(d.Categories, c)
}

// HasObservedChange reports whether d carries at least one category other than
// [CategoryUnknownCoverage].
func (d DeclDiff) HasObservedChange() bool {
	for _, c := range d.Categories {
		if c != CategoryUnknownCoverage {
			return true
		}
	}
	return false
}

// HasSemanticOrTrustFinding reports whether d carries a semantic, structural,
// definition, proof, axiom, trust-flag, addition, or removal finding.
func (d DeclDiff) HasSemanticOrTrustFinding() bool {
	for _, c := range d.Categories {
		switch c {
		case CategoryAdded,
			CategoryRemoved,
			CategoryKindChanged,
			CategoryStructuralTypeChange,
			CategoryChangedDefinitionBehindTheorem,
			CategoryDefinitionBodyChange,
			CategoryProofBodyChange,
			CategoryAxiomAdded,
			CategoryAxiomRemoved,
			CategoryTrustFlagChange:
			return true
		}
	}
	return false
}

// Report is the deterministic, soundness-preserving result of [Compare].
type Report struct {
	Schema              string       `json:"schema"`
	Status              Status       `json:"status"`
	Complete            bool         `json:"complete"`
	Before              SnapshotMeta `json:"before"`
	After               SnapshotMeta `json:"after"`
	UnavailableEvidence []string     `json:"unavailableEvidence,omitempty"`
	Limitations         []string     `json:"limitations,omitempty"`
	Summary             Summary      `json:"summary"`
	Modules             []ModuleDiff `json:"modules"`
	Declarations        []DeclDiff   `json:"declarations,omitempty"`
}

// HasCategory reports whether at least one declaration in r carries c.
func (r *Report) HasCategory(c Category) bool {
	return r != nil && r.Summary.Categories[c] > 0
}

// HasFindings reports whether r contains any semantic, structural, or trust
// finding across its declarations.
func (r *Report) HasFindings() bool {
	if r == nil {
		return false
	}
	for _, d := range r.Declarations {
		if d.HasSemanticOrTrustFinding() {
			return true
		}
	}
	return false
}

// HasStrictFindings reports whether r fails strict mode: any semantic/trust
// finding, alpha/metadata type change, unknown coverage, or incomplete report.
func (r *Report) HasStrictFindings() bool {
	if r == nil {
		return false
	}
	if !r.Complete || r.HasFindings() {
		return true
	}
	return r.HasCategory(CategoryAlphaMetadataTypeChange) || r.HasCategory(CategoryUnknownCoverage)
}

// FormatSummary returns a single-line human summary with denominators and
// incomplete-coverage status.
func (r *Report) FormatSummary() string {
	if r == nil {
		return "leandiff: nil report"
	}
	var b strings.Builder
	fmt.Fprintf(&b, "leandiff (%s): before=%d after=%d compared=%d changed=%d verified_unchanged=%d",
		r.Status,
		r.Summary.BeforeCount, r.Summary.AfterCount, r.Summary.ComparedCount,
		r.Summary.ChangedCount, r.Summary.VerifiedUnchangedCount)
	var parts []string
	for _, c := range categoryOrder {
		if n := r.Summary.Categories[c]; n > 0 {
			parts = append(parts, fmt.Sprintf("%s=%d", c, n))
		}
	}
	if len(parts) > 0 {
		fmt.Fprintf(&b, " | %s", strings.Join(parts, " "))
	}
	if !r.Complete && len(r.UnavailableEvidence) > 0 {
		fmt.Fprintf(&b, " | unavailable=%s", strings.Join(r.UnavailableEvidence, ","))
	}
	return b.String()
}

type indexedSnapshot struct {
	caps    Capabilities
	records []Record
	byKey   map[Key]Record
	byName  map[string][]Record
}

func indexSnapshot(s *Snapshot, label string) (*indexedSnapshot, error) {
	if s == nil {
		return nil, fmt.Errorf("compare snapshots: nil %s snapshot", label)
	}
	idx := &indexedSnapshot{
		caps:    s.Capabilities,
		records: make([]Record, len(s.Records)),
		byKey:   make(map[Key]Record, len(s.Records)),
		byName:  make(map[string][]Record, len(s.Records)),
	}
	for i, orig := range s.Records {
		r := orig
		if err := normalizeRecord(&r); err != nil {
			return nil, fmt.Errorf("compare snapshots: %s: %w", label, err)
		}
		k := r.Key()
		if _, dup := idx.byKey[k]; dup {
			return nil, fmt.Errorf("compare snapshots: %s: duplicate declaration key %s", label, k)
		}
		idx.records[i] = r
		idx.byKey[k] = r
		idx.byName[r.Name] = append(idx.byName[r.Name], r)
	}
	if idx.caps.HasTypeExpr {
		idx.caps.HasTypeHashes = true
	}
	return idx, nil
}

func recordPresence(idx *indexedSnapshot, r Record) RecordPresence {
	if r.Presence != nil {
		p := *r.Presence
		if p.TypeExpr && r.CanonicalTypeHash != "" && r.ExactTypeHash != "" {
			p.TypeHashes = true
		}
		return p
	}
	return RecordPresence{
		Kind:         idx.caps.HasKind && r.Kind != "",
		TypeText:     idx.caps.HasTypeText && r.Type != "",
		TypeHashes:   idx.caps.HasTypeHashes && r.CanonicalTypeHash != "" && r.ExactTypeHash != "",
		TypeExpr:     idx.caps.HasTypeExpr && len(r.TypeExpr) > 0,
		Body:         idx.caps.HasBody && (len(r.Body) > 0 || r.CanonicalBodyHash != "" || r.ExactBodyHash != ""),
		Dependencies: idx.caps.HasDependencies,
		Axioms:       idx.caps.HasAxioms,
		TrustFlags:   idx.caps.HasTrustFlags,
		Provenance:   idx.caps.HasProvenance && hasProvenance(r.Provenance),
	}
}

// Compare diffs two declaration snapshots and returns a deterministic [Report]
// with explicit categories, dependency propagation, and coverage status.
func Compare(before, after *Snapshot) (*Report, error) {
	bIdx, err := indexSnapshot(before, "before")
	if err != nil {
		return nil, err
	}
	aIdx, err := indexSnapshot(after, "after")
	if err != nil {
		return nil, err
	}

	hasKind := bIdx.caps.HasKind && aIdx.caps.HasKind
	hasTypeHashes := bIdx.caps.HasTypeHashes && aIdx.caps.HasTypeHashes
	hasBody := bIdx.caps.HasBody && aIdx.caps.HasBody
	hasDeps := bIdx.caps.HasDependencies && aIdx.caps.HasDependencies
	hasAxioms := bIdx.caps.HasAxioms && aIdx.caps.HasAxioms
	hasTrust := bIdx.caps.HasTrustFlags && aIdx.caps.HasTrustFlags

	var snapUnavailable []string
	var limitations []string
	limitations = append(limitations, before.Limitations...)
	limitations = append(limitations, after.Limitations...)

	if !hasKind {
		snapUnavailable = append(snapUnavailable, "kind")
		limitations = append(limitations, "declaration kind unavailable in one or both snapshots")
	}
	if !hasTypeHashes {
		snapUnavailable = append(snapUnavailable, "type_hashes")
		limitations = append(limitations, "canonical/exact type hashes unavailable in one or both snapshots")
	}
	if !hasBody {
		snapUnavailable = append(snapUnavailable, "body")
		limitations = append(limitations, "declaration bodies and body hashes unavailable in one or both snapshots; definition and proof body edits cannot be ruled out")
	}
	if !hasDeps {
		snapUnavailable = append(snapUnavailable, "dependencies")
		limitations = append(limitations, "dependency graphs unavailable in one or both snapshots; changed definitions behind theorems cannot be detected")
	}
	if !hasAxioms {
		snapUnavailable = append(snapUnavailable, "axioms")
		limitations = append(limitations, "transitive axioms unavailable in one or both snapshots; axiom additions or removals cannot be detected")
	}
	if !hasTrust {
		snapUnavailable = append(snapUnavailable, "trust_flags")
		limitations = append(limitations, "trust flags unavailable in one or both snapshots; unsafe, extern, or implementedBy changes cannot be detected")
	}

	// Collect all keys and modules deterministically.
	keySet := make(map[Key]struct{}, len(bIdx.byKey)+len(aIdx.byKey))
	modSet := make(map[string]struct{})
	for k := range bIdx.byKey {
		keySet[k] = struct{}{}
		modSet[k.Module] = struct{}{}
	}
	for k := range aIdx.byKey {
		keySet[k] = struct{}{}
		modSet[k.Module] = struct{}{}
	}
	allKeys := make([]Key, 0, len(keySet))
	for k := range keySet {
		allKeys = append(allKeys, k)
	}
	slices.SortFunc(allKeys, compareKeys)

	allMods := make([]string, 0, len(modSet))
	for m := range modSet {
		allMods = append(allMods, m)
	}
	slices.Sort(allMods)

	// Pass 1: direct per-declaration analysis.
	type declWork struct {
		key                    Key
		inBefore               bool
		inAfter                bool
		b                      Record
		a                      Record
		bPres                  RecordPresence
		aPres                  RecordPresence
		diff                   DeclDiff
		presentationCandidate  bool
		hasMissingEvidence     bool
		isChangedDef           bool
		isDefUnverified        bool
		observedDirectSemantic bool
	}

	workByKey := make(map[Key]*declWork, len(allKeys))
	changedDefNames := make(map[string]bool)
	unverifiedDefNames := make(map[string]bool)

	for _, k := range allKeys {
		b, inB := bIdx.byKey[k]
		a, inA := aIdx.byKey[k]
		w := &declWork{
			key:      k,
			inBefore: inB,
			inAfter:  inA,
			b:        b,
			a:        a,
			diff: DeclDiff{
				Module: k.Module,
				Name:   k.Name,
			},
		}
		if inB {
			w.bPres = recordPresence(bIdx, b)
		}
		if inA {
			w.aPres = recordPresence(aIdx, a)
		}
		workByKey[k] = w

		if !inB && inA {
			w.diff.AfterKind = a.Kind
			w.diff.AfterType = a.Type
			w.diff.AfterCanonicalTypeHash = a.CanonicalTypeHash
			w.diff.AfterExactTypeHash = a.ExactTypeHash
			w.diff.AfterCanonicalBodyHash = a.CanonicalBodyHash
			w.diff.AfterExactBodyHash = a.ExactBodyHash
			addCategory(&w.diff, CategoryAdded)
			if isDefinitionKind(a.Kind) {
				changedDefNames[k.Name] = true
			}
			continue
		}
		if inB && !inA {
			w.diff.BeforeKind = b.Kind
			w.diff.BeforeType = b.Type
			w.diff.BeforeCanonicalTypeHash = b.CanonicalTypeHash
			w.diff.BeforeExactTypeHash = b.ExactTypeHash
			w.diff.BeforeCanonicalBodyHash = b.CanonicalBodyHash
			w.diff.BeforeExactBodyHash = b.ExactBodyHash
			addCategory(&w.diff, CategoryRemoved)
			if isDefinitionKind(b.Kind) {
				changedDefNames[k.Name] = true
			}
			continue
		}

		// Present in both snapshots.
		bPres := w.bPres
		aPres := w.aPres
		pairHasKind := bPres.Kind && aPres.Kind
		pairHasTypeText := bPres.TypeText && aPres.TypeText
		pairHasTypeHashes := bPres.TypeHashes && aPres.TypeHashes
		pairHasDeps := bPres.Dependencies && aPres.Dependencies
		pairHasAxioms := bPres.Axioms && aPres.Axioms
		pairHasTrust := bPres.TrustFlags && aPres.TrustFlags

		w.diff.BeforeKind = b.Kind
		w.diff.AfterKind = a.Kind
		w.diff.BeforeType = b.Type
		w.diff.AfterType = a.Type
		w.diff.BeforeCanonicalTypeHash = b.CanonicalTypeHash
		w.diff.AfterCanonicalTypeHash = a.CanonicalTypeHash
		w.diff.BeforeExactTypeHash = b.ExactTypeHash
		w.diff.AfterExactTypeHash = a.ExactTypeHash
		w.diff.BeforeCanonicalBodyHash = b.CanonicalBodyHash
		w.diff.AfterCanonicalBodyHash = a.CanonicalBodyHash
		w.diff.BeforeExactBodyHash = b.ExactBodyHash
		w.diff.AfterExactBodyHash = a.ExactBodyHash

		if pairHasTypeText && b.Type != a.Type {
			w.diff.TypeTextChanged = true
		}

		// 1. Kind change.
		if pairHasKind {
			if b.Kind != a.Kind {
				addCategory(&w.diff, CategoryKindChanged)
				w.observedDirectSemantic = true
			}
		} else {
			w.hasMissingEvidence = true
			w.diff.UnavailableEvidence = append(w.diff.UnavailableEvidence, "kind")
		}

		// 2. Type structural / alpha-metadata / presentation analysis.
		bHasTypeHash := bPres.TypeHashes && b.CanonicalTypeHash != "" && b.ExactTypeHash != ""
		aHasTypeHash := aPres.TypeHashes && a.CanonicalTypeHash != "" && a.ExactTypeHash != ""
		if pairHasTypeHashes && bHasTypeHash && aHasTypeHash {
			switch {
			case b.CanonicalTypeHash != a.CanonicalTypeHash:
				addCategory(&w.diff, CategoryStructuralTypeChange)
				w.observedDirectSemantic = true
			case b.ExactTypeHash != a.ExactTypeHash:
				addCategory(&w.diff, CategoryAlphaMetadataTypeChange)
			case w.diff.TypeTextChanged:
				w.presentationCandidate = true
			}
		} else {
			w.hasMissingEvidence = true
			w.diff.UnavailableEvidence = append(w.diff.UnavailableEvidence, "type_hashes")
			if w.diff.TypeTextChanged {
				w.diff.Notes = append(w.diff.Notes, "printed type changed without type hashes to classify structural vs presentation change")
			}
		}

		// 3. Body analysis (for def, opaque, theorem, or unknown kind).
		kindBoth := pairHasKind && b.Kind == a.Kind
		bNeedsBody := expectsBody(b.Kind) || !bPres.Kind
		aNeedsBody := expectsBody(a.Kind) || !aPres.Kind
		if bNeedsBody || aNeedsBody {
			bHasBodyHash := bPres.Body && (b.CanonicalBodyHash != "" || b.ExactBodyHash != "")
			aHasBodyHash := aPres.Body && (a.CanonicalBodyHash != "" || a.ExactBodyHash != "")
			bodyUsesChanged := pairHasDeps && !slices.Equal(b.BodyUses, a.BodyUses)

			if bHasBodyHash && aHasBodyHash {
				bodyChanged := b.CanonicalBodyHash != a.CanonicalBodyHash || b.ExactBodyHash != a.ExactBodyHash
				if bodyChanged || (kindBoth && b.Kind == "theorem" && bodyUsesChanged) {
					if kindBoth && b.Kind == "theorem" {
						if !w.diff.HasCategory(CategoryStructuralTypeChange) {
							addCategory(&w.diff, CategoryProofBodyChange)
							w.observedDirectSemantic = true
						}
					} else if isBodyDefinitionKind(b.Kind) || isBodyDefinitionKind(a.Kind) {
						addCategory(&w.diff, CategoryDefinitionBodyChange)
						w.observedDirectSemantic = true
					}
				}
			} else {
				// Only mark body missing if the side that lacks a body actually needs one.
				if (bNeedsBody && !bHasBodyHash) || (aNeedsBody && !aHasBodyHash) {
					w.hasMissingEvidence = true
					w.diff.UnavailableEvidence = append(w.diff.UnavailableEvidence, "body")
					if isBodyDefinitionKind(b.Kind) || isBodyDefinitionKind(a.Kind) || !bPres.Kind || !aPres.Kind {
						w.isDefUnverified = true
					}
				}
				// Even without body hashes, observed bodyUses changes are actionable evidence.
				if bodyUsesChanged {
					if kindBoth && b.Kind == "theorem" {
						if !w.diff.HasCategory(CategoryStructuralTypeChange) {
							addCategory(&w.diff, CategoryProofBodyChange)
							w.observedDirectSemantic = true
						}
					} else if isBodyDefinitionKind(b.Kind) || isBodyDefinitionKind(a.Kind) {
						addCategory(&w.diff, CategoryDefinitionBodyChange)
						w.observedDirectSemantic = true
					}
				}
			}
		}

		// 4. Axiom diff.
		if pairHasAxioms {
			added := setDiff(a.Axioms, b.Axioms)
			removed := setDiff(b.Axioms, a.Axioms)
			if len(added) > 0 {
				w.diff.AddedAxioms = added
				addCategory(&w.diff, CategoryAxiomAdded)
				w.observedDirectSemantic = true
			}
			if len(removed) > 0 {
				w.diff.RemovedAxioms = removed
				addCategory(&w.diff, CategoryAxiomRemoved)
				w.observedDirectSemantic = true
			}
		} else {
			w.hasMissingEvidence = true
			w.diff.UnavailableEvidence = append(w.diff.UnavailableEvidence, "axioms")
		}

		// 5. Trust flags diff.
		if pairHasTrust {
			if tc := diffTrustFlags(b, a); len(tc) > 0 {
				w.diff.TrustChanges = tc
				addCategory(&w.diff, CategoryTrustFlagChange)
				w.observedDirectSemantic = true
			}
		} else {
			w.hasMissingEvidence = true
			w.diff.UnavailableEvidence = append(w.diff.UnavailableEvidence, "trust_flags")
		}

		// Record whether this declaration is a changed definition or unverified definition
		// for downstream theorem propagation.
		if isDefinitionKind(b.Kind) || isDefinitionKind(a.Kind) {
			if w.diff.HasCategory(CategoryDefinitionBodyChange) ||
				w.diff.HasCategory(CategoryStructuralTypeChange) ||
				w.diff.HasCategory(CategoryKindChanged) ||
				w.diff.HasCategory(CategoryAxiomAdded) ||
				w.diff.HasCategory(CategoryAxiomRemoved) ||
				w.diff.HasCategory(CategoryTrustFlagChange) {
				w.isChangedDef = true
				changedDefNames[k.Name] = true
			}
			if w.isDefUnverified || !pairHasDeps {
				unverifiedDefNames[k.Name] = true
			}
		}
	}

	// Pass 2: transitive dependency propagation for changed definitions behind
	// theorems and unverified/external dependency checks.
	var anyExternalDeps bool
	var anyMissingDeclEvidence bool

	for _, k := range allKeys {
		w := workByKey[k]
		if !w.inBefore || !w.inAfter {
			continue
		}

		pairHasDeps := w.bPres.Dependencies && w.aPres.Dependencies
		if pairHasDeps {
			bTypeDeps := typeReachable(bIdx, w.b)
			aTypeDeps := typeReachable(aIdx, w.a)
			bAllDeps := allReachable(bIdx, w.b)
			aAllDeps := allReachable(aIdx, w.a)
			typeDeps := unionSets(bTypeDeps, aTypeDeps)
			allDeps := unionSets(bAllDeps, aAllDeps)
			delete(bAllDeps, k.Name)
			delete(aAllDeps, k.Name)
			delete(typeDeps, k.Name)
			delete(allDeps, k.Name)

			// Check for external/uninspected dependencies or dependencies whose own
			// definition body or dependency graph was missing in the snapshot where
			// they are referenced.
			unverifiedSet := make(map[string]struct{})
			for dep := range bAllDeps {
				recs := bIdx.byName[dep]
				if len(recs) == 0 || unverifiedDefNames[dep] || anyDefUnverified(bIdx, recs) {
					unverifiedSet[dep] = struct{}{}
				}
			}
			for dep := range aAllDeps {
				recs := aIdx.byName[dep]
				if len(recs) == 0 || unverifiedDefNames[dep] || anyDefUnverified(aIdx, recs) {
					unverifiedSet[dep] = struct{}{}
				}
			}
			if len(unverifiedSet) > 0 {
				unverified := make([]string, 0, len(unverifiedSet))
				for dep := range unverifiedSet {
					unverified = append(unverified, dep)
				}
				slices.Sort(unverified)
				w.diff.UnverifiedDeps = unverified
				w.diff.UnavailableEvidence = append(w.diff.UnavailableEvidence, "external_dependencies")
				anyExternalDeps = true
			}

			// Check changed definitions behind theorems.
			isTheorem := w.b.Kind == "theorem" || w.a.Kind == "theorem"
			typeUnchanged := (w.bPres.TypeText && w.aPres.TypeText && w.b.Type == w.a.Type) ||
				(w.bPres.TypeHashes && w.aPres.TypeHashes && w.b.CanonicalTypeHash != "" && w.b.CanonicalTypeHash == w.a.CanonicalTypeHash)
			if isTheorem && typeUnchanged {
				var changedType, changedProof []string
				for dep := range typeDeps {
					if changedDefNames[dep] {
						changedType = append(changedType, dep)
					}
				}
				for dep := range allDeps {
					if _, inType := typeDeps[dep]; inType {
						continue
					}
					if changedDefNames[dep] {
						changedProof = append(changedProof, dep)
					}
				}
				if len(changedType) > 0 || len(changedProof) > 0 {
					slices.Sort(changedType)
					slices.Sort(changedProof)
					combined := sortCompact(append(slices.Clone(changedType), changedProof...))
					w.diff.ChangedDeps = combined
					w.diff.ChangedTypeDeps = changedType
					w.diff.ChangedProofDeps = changedProof
					addCategory(&w.diff, CategoryChangedDefinitionBehindTheorem)
					w.observedDirectSemantic = true
				}
			}
		} else {
			w.hasMissingEvidence = true
			w.diff.UnavailableEvidence = append(w.diff.UnavailableEvidence, "dependencies")
		}

		// Presentation-only applies ONLY when exact & canonical type hashes match,
		// printed type differs, and NO semantic/body/axiom/trust/dep-def change was observed.
		if w.presentationCandidate && !w.observedDirectSemantic {
			addCategory(&w.diff, CategoryPresentationOnly)
		}

		w.diff.UnavailableEvidence = sortCompact(w.diff.UnavailableEvidence)
		w.diff.Notes = sortCompact(w.diff.Notes)

		if len(w.diff.UnavailableEvidence) > 0 {
			addCategory(&w.diff, CategoryUnknownCoverage)
			if w.hasMissingEvidence {
				anyMissingDeclEvidence = true
			}
		}

		sortCategories(&w.diff)
	}

	// Build module summaries, report summary, and final declaration list.
	modMap := make(map[string]*ModuleDiff, len(allMods))
	modBeforeSHA := make(map[string]map[string]struct{}, len(allMods))
	modAfterSHA := make(map[string]map[string]struct{}, len(allMods))
	for _, m := range allMods {
		modMap[m] = &ModuleDiff{
			Module:     m,
			Categories: make(map[Category]int),
		}
		modBeforeSHA[m] = make(map[string]struct{})
		modAfterSHA[m] = make(map[string]struct{})
	}

	summary := Summary{
		BeforeCount: len(bIdx.records),
		AfterCount:  len(aIdx.records),
		Categories:  make(map[Category]int),
	}

	var decls []DeclDiff
	for _, k := range allKeys {
		w := workByKey[k]
		md := modMap[k.Module]
		if w.inBefore {
			md.BeforeCount++
			if w.bPres.Provenance && w.b.Provenance.BuildSHA256 != "" {
				modBeforeSHA[k.Module][w.b.Provenance.BuildSHA256] = struct{}{}
			}
		}
		if w.inAfter {
			md.AfterCount++
			if w.aPres.Provenance && w.a.Provenance.BuildSHA256 != "" {
				modAfterSHA[k.Module][w.a.Provenance.BuildSHA256] = struct{}{}
			}
		}
		if w.inBefore && w.inAfter {
			summary.ComparedCount++
			md.ComparedCount++
		}

		for _, c := range w.diff.Categories {
			summary.Categories[c]++
			md.Categories[c]++
		}

		if w.diff.HasObservedChange() {
			summary.ChangedCount++
			md.ChangedCount++
		} else if w.inBefore && w.inAfter {
			summary.NoObservedChangeCount++
			md.NoObservedChangeCount++
			if len(w.diff.Categories) == 0 {
				summary.VerifiedUnchangedCount++
				md.VerifiedUnchangedCount++
			}
		}

		if len(w.diff.Categories) > 0 {
			decls = append(decls, w.diff)
		}
	}

	modules := make([]ModuleDiff, 0, len(allMods))
	for _, m := range allMods {
		md := modMap[m]
		if len(modBeforeSHA[m]) > 0 || len(modAfterSHA[m]) > 0 {
			md.BuildSHA256Changed = !equalStringSets(modBeforeSHA[m], modAfterSHA[m])
		}
		modules = append(modules, *md)
	}

	reportUnavailable := slices.Clone(snapUnavailable)
	if anyExternalDeps {
		reportUnavailable = append(reportUnavailable, "external_dependencies")
		limitations = append(limitations, "one or more compared declarations depend on external or uninspected symbols absent from one or both snapshots")
	}
	if anyMissingDeclEvidence {
		for _, d := range decls {
			for _, u := range d.UnavailableEvidence {
				reportUnavailable = append(reportUnavailable, u)
			}
		}
		limitations = append(limitations, "one or more compared declarations lacked per-declaration evidence")
	}
	reportUnavailable = sortCompact(reportUnavailable)
	limitations = sortCompact(limitations)

	complete := len(reportUnavailable) == 0 && summary.Categories[CategoryUnknownCoverage] == 0
	status := StatusComplete
	if !complete {
		status = StatusIncomplete
	}

	return &Report{
		Schema:   ReportSchema,
		Status:   status,
		Complete: complete,
		Before: SnapshotMeta{
			Source:       before.Source,
			Format:       before.Format,
			Declarations: len(bIdx.records),
			Capabilities: bIdx.caps,
			Limitations:  sortCompact(before.Limitations),
		},
		After: SnapshotMeta{
			Source:       after.Source,
			Format:       after.Format,
			Declarations: len(aIdx.records),
			Capabilities: aIdx.caps,
			Limitations:  sortCompact(after.Limitations),
		},
		UnavailableEvidence: reportUnavailable,
		Limitations:         limitations,
		Summary:             summary,
		Modules:             modules,
		Declarations:        decls,
	}, nil
}

// WriteJSON encodes r as indented JSON to w.
func WriteJSON(w io.Writer, r *Report) error {
	if r == nil {
		return fmt.Errorf("write json report: nil report")
	}
	enc := json.NewEncoder(w)
	enc.SetIndent("", "  ")
	if err := enc.Encode(r); err != nil {
		return fmt.Errorf("write json report: %w", err)
	}
	return nil
}

// WriteText writes a deterministic human-readable summary and declaration diff
// report to w.
func WriteText(w io.Writer, r *Report) error {
	if r == nil {
		return fmt.Errorf("write text report: nil report")
	}
	var b strings.Builder
	fmt.Fprintf(&b, "leandiff report (schema=%s status=%s complete=%t)\n", r.Schema, r.Status, r.Complete)
	if r.Before.Source != "" || r.After.Source != "" {
		fmt.Fprintf(&b, "before: %s (format=%s declarations=%d)\n", sourceName(r.Before.Source), r.Before.Format, r.Before.Declarations)
		fmt.Fprintf(&b, "after:  %s (format=%s declarations=%d)\n", sourceName(r.After.Source), r.After.Format, r.After.Declarations)
	}
	fmt.Fprintf(&b, "summary: before=%d after=%d compared=%d changed=%d no_observed_change=%d verified_unchanged=%d\n",
		r.Summary.BeforeCount, r.Summary.AfterCount, r.Summary.ComparedCount,
		r.Summary.ChangedCount, r.Summary.NoObservedChangeCount, r.Summary.VerifiedUnchangedCount)

	var catParts []string
	for _, c := range categoryOrder {
		if n := r.Summary.Categories[c]; n > 0 {
			catParts = append(catParts, fmt.Sprintf("%s=%d", c, n))
		}
	}
	if len(catParts) > 0 {
		fmt.Fprintf(&b, "categories: %s\n", strings.Join(catParts, ", "))
	}

	if !r.Complete {
		if len(r.UnavailableEvidence) > 0 {
			fmt.Fprintf(&b, "unavailable_evidence: %s\n", strings.Join(r.UnavailableEvidence, ", "))
		}
		if len(r.Limitations) > 0 {
			b.WriteString("limitations:\n")
			for _, lim := range r.Limitations {
				fmt.Fprintf(&b, "  - %s\n", lim)
			}
		}
		b.WriteString("note: matching type hashes do not establish semantic equivalence under incomplete coverage\n")
	}

	if len(r.Modules) > 0 {
		b.WriteString("\nmodules:\n")
		for _, m := range r.Modules {
			var mParts []string
			for _, c := range categoryOrder {
				if n := m.Categories[c]; n > 0 {
					mParts = append(mParts, fmt.Sprintf("%s=%d", c, n))
				}
			}
			extra := ""
			if len(mParts) > 0 {
				extra = " [" + strings.Join(mParts, ", ") + "]"
			}
			fmt.Fprintf(&b, "  %s: before=%d after=%d compared=%d changed=%d verified_unchanged=%d%s\n",
				m.Module, m.BeforeCount, m.AfterCount, m.ComparedCount, m.ChangedCount, m.VerifiedUnchangedCount, extra)
		}
	}

	var observed []DeclDiff
	var onlyUnknown []DeclDiff
	for _, d := range r.Declarations {
		if d.HasObservedChange() {
			observed = append(observed, d)
		} else {
			onlyUnknown = append(onlyUnknown, d)
		}
	}

	if len(observed) > 0 {
		b.WriteString("\ndeclarations:\n")
		for _, d := range observed {
			cats := make([]string, len(d.Categories))
			for i, c := range d.Categories {
				cats[i] = string(c)
			}
			fmt.Fprintf(&b, "  %s:%s [%s]\n", d.Module, d.Name, strings.Join(cats, ", "))
			if d.HasCategory(CategoryKindChanged) {
				fmt.Fprintf(&b, "    kind: %s -> %s\n", d.BeforeKind, d.AfterKind)
			}
			if d.TypeTextChanged {
				fmt.Fprintf(&b, "    before type: %s\n", d.BeforeType)
				fmt.Fprintf(&b, "    after  type: %s\n", d.AfterType)
			}
			if len(d.ChangedDeps) > 0 {
				fmt.Fprintf(&b, "    changed_deps: %s\n", strings.Join(d.ChangedDeps, ", "))
			}
			if len(d.ChangedTypeDeps) > 0 {
				fmt.Fprintf(&b, "    changed_type_deps: %s\n", strings.Join(d.ChangedTypeDeps, ", "))
			}
			if len(d.ChangedProofDeps) > 0 {
				fmt.Fprintf(&b, "    changed_proof_deps: %s\n", strings.Join(d.ChangedProofDeps, ", "))
			}
			if len(d.AddedAxioms) > 0 {
				fmt.Fprintf(&b, "    added_axioms: %s\n", formatAxiomList(d.AddedAxioms))
			}
			if len(d.RemovedAxioms) > 0 {
				fmt.Fprintf(&b, "    removed_axioms: %s\n", formatAxiomList(d.RemovedAxioms))
			}
			if len(d.TrustChanges) > 0 {
				fmt.Fprintf(&b, "    trust_changes: %s\n", strings.Join(d.TrustChanges, "; "))
			}
			if len(d.UnverifiedDeps) > 0 {
				fmt.Fprintf(&b, "    unverified_deps: %s\n", strings.Join(d.UnverifiedDeps, ", "))
			}
			if len(d.UnavailableEvidence) > 0 {
				fmt.Fprintf(&b, "    unavailable_evidence: %s\n", strings.Join(d.UnavailableEvidence, ", "))
			}
			for _, note := range d.Notes {
				fmt.Fprintf(&b, "    note: %s\n", note)
			}
		}
	}

	if len(onlyUnknown) > 0 {
		fmt.Fprintf(&b, "\nunverified_without_observed_change: %d declaration(s)\n", len(onlyUnknown))
		if len(onlyUnknown) <= 10 {
			for _, d := range onlyUnknown {
				fmt.Fprintf(&b, "  %s:%s [unknown_coverage] unavailable=%s\n",
					d.Module, d.Name, strings.Join(d.UnavailableEvidence, ","))
			}
		} else {
			b.WriteString("  (use -json for the full list of unverified declarations)\n")
		}
	}

	if _, err := io.WriteString(w, b.String()); err != nil {
		return fmt.Errorf("write text report: %w", err)
	}
	return nil
}

func formatAxiomList(names []string) string {
	parts := make([]string, len(names))
	for i, n := range names {
		parts[i] = fmt.Sprintf("%s (%s)", n, axioms.ClassifyAxiom(n))
	}
	return strings.Join(parts, ", ")
}

func expectsBody(kind string) bool {
	switch kind {
	case "def", "theorem", "opaque":
		return true
	default:
		return false
	}
}

func isBodyDefinitionKind(kind string) bool {
	return kind == "def" || kind == "opaque"
}

func anyDefUnverified(idx *indexedSnapshot, recs []Record) bool {
	for _, r := range recs {
		p := recordPresence(idx, r)
		if isBodyDefinitionKind(r.Kind) && (!p.Body || (r.CanonicalBodyHash == "" && r.ExactBodyHash == "")) {
			return true
		}
		if isDefinitionKind(r.Kind) && !p.Dependencies {
			return true
		}
	}
	return false
}

func isDefinitionKind(kind string) bool {
	switch kind {
	case "def", "opaque", "inductive", "constructor", "recursor", "axiom", "quot":
		return true
	default:
		return false
	}
}

func typeReachable(idx *indexedSnapshot, r Record) map[string]struct{} {
	seeds := make([]string, 0, len(r.TypeUses)+len(r.TypeTransitiveDeps))
	seeds = append(seeds, r.TypeUses...)
	seeds = append(seeds, r.TypeTransitiveDeps...)
	return walkDeps(idx, seeds)
}

func allReachable(idx *indexedSnapshot, r Record) map[string]struct{} {
	seeds := make([]string, 0, len(r.TypeUses)+len(r.BodyUses)+len(r.TypeTransitiveDeps)+len(r.TransitiveDeps))
	seeds = append(seeds, r.TypeUses...)
	seeds = append(seeds, r.BodyUses...)
	seeds = append(seeds, r.TypeTransitiveDeps...)
	seeds = append(seeds, r.TransitiveDeps...)
	return walkDeps(idx, seeds)
}

func walkDeps(idx *indexedSnapshot, seeds []string) map[string]struct{} {
	visited := make(map[string]struct{}, len(seeds))
	queue := make([]string, 0, len(seeds))
	enqueue := func(names []string) {
		for _, n := range names {
			if n == "" {
				continue
			}
			if _, seen := visited[n]; seen {
				continue
			}
			visited[n] = struct{}{}
			queue = append(queue, n)
		}
	}
	enqueue(seeds)
	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		for _, rec := range idx.byName[cur] {
			enqueue(rec.TypeUses)
			enqueue(rec.BodyUses)
			enqueue(rec.TypeTransitiveDeps)
			enqueue(rec.TransitiveDeps)
		}
	}
	return visited
}

func unionSets(a, b map[string]struct{}) map[string]struct{} {
	out := make(map[string]struct{}, len(a)+len(b))
	for k := range a {
		out[k] = struct{}{}
	}
	for k := range b {
		out[k] = struct{}{}
	}
	return out
}

func setDiff(a, b []string) []string {
	if len(a) == 0 {
		return nil
	}
	bSet := make(map[string]struct{}, len(b))
	for _, x := range b {
		bSet[x] = struct{}{}
	}
	var out []string
	for _, x := range a {
		if _, ok := bSet[x]; !ok {
			out = append(out, x)
		}
	}
	return sortCompact(out)
}

func equalStringSets(a, b map[string]struct{}) bool {
	if len(a) != len(b) {
		return false
	}
	for k := range a {
		if _, ok := b[k]; !ok {
			return false
		}
	}
	return true
}

func diffTrustFlags(b, a Record) []string {
	var changes []string
	if b.Unsafe != a.Unsafe {
		changes = append(changes, fmt.Sprintf("unsafe: %t -> %t", b.Unsafe, a.Unsafe))
	}
	if b.Extern != a.Extern {
		changes = append(changes, fmt.Sprintf("extern: %t -> %t", b.Extern, a.Extern))
	}
	bImpl := derefString(b.ImplementedBy)
	aImpl := derefString(a.ImplementedBy)
	if bImpl != aImpl {
		changes = append(changes, fmt.Sprintf("implementedBy: %s -> %s", displayOpt(bImpl), displayOpt(aImpl)))
	}
	if !slices.Equal(b.UnsafeDeps, a.UnsafeDeps) {
		changes = append(changes, fmt.Sprintf("unsafeDeps: [%s] -> [%s]", strings.Join(b.UnsafeDeps, ","), strings.Join(a.UnsafeDeps, ",")))
	}
	if !slices.Equal(b.ExternDeps, a.ExternDeps) {
		changes = append(changes, fmt.Sprintf("externDeps: [%s] -> [%s]", strings.Join(b.ExternDeps, ","), strings.Join(a.ExternDeps, ",")))
	}
	if !slices.Equal(b.ImplementedByDeps, a.ImplementedByDeps) {
		changes = append(changes, fmt.Sprintf("implementedByDeps: [%s] -> [%s]", strings.Join(b.ImplementedByDeps, ","), strings.Join(a.ImplementedByDeps, ",")))
	}
	if b.TrueConclusion != a.TrueConclusion {
		changes = append(changes, fmt.Sprintf("trueConclusion: %t -> %t", b.TrueConclusion, a.TrueConclusion))
	}
	if b.FalseHypothesis != a.FalseHypothesis {
		changes = append(changes, fmt.Sprintf("falseHypothesis: %t -> %t", b.FalseHypothesis, a.FalseHypothesis))
	}
	if b.CheckedConclusion != a.CheckedConclusion {
		changes = append(changes, fmt.Sprintf("checkedConclusion: %t -> %t", b.CheckedConclusion, a.CheckedConclusion))
	}
	slices.Sort(changes)
	return changes
}

func derefString(p *string) string {
	if p == nil {
		return ""
	}
	return *p
}

func displayOpt(s string) string {
	if s == "" {
		return "<none>"
	}
	return s
}

func addCategory(d *DeclDiff, c Category) {
	if !slices.Contains(d.Categories, c) {
		d.Categories = append(d.Categories, c)
	}
}

func sortCategories(d *DeclDiff) {
	slices.SortFunc(d.Categories, func(a, b Category) int {
		return cmp.Or(cmp.Compare(categoryRank(a), categoryRank(b)), cmp.Compare(a, b))
	})
}
