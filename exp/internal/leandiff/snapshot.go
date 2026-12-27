package leandiff

import (
	"bytes"
	"cmp"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"slices"
	"strings"

	"github.com/tmc/golean/environment"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

// SnapshotSchema identifies the native JSON envelope written by [Capture] and
// accepted by [Parse].
const SnapshotSchema = "golean.leandiff.snapshot/v1"

// Format names the wire encoding from which a [Snapshot] was parsed or captured.
type Format string

const (
	FormatSnapshot    Format = "leandiff-snapshot"
	FormatDeclaration Format = "environment-declaration"
	FormatInspection  Format = "environment-inspection"
	FormatSummary     Format = "environment-summary"
	FormatTuple6      Format = "tuple6-jsonl"
)

// Key uniquely identifies a declaration within a snapshot.
type Key struct {
	Module string `json:"module"`
	Name   string `json:"name"`
}

// String formats k as "module:name" (or "name" if module is empty).
func (k Key) String() string {
	if k.Module == "" {
		return k.Name
	}
	return k.Module + ":" + k.Name
}

// Capabilities records which evidence classes are present in a [Snapshot].
// A false value means the snapshot format did not capture that evidence, not
// that the corresponding declarations were unchanged.
type Capabilities struct {
	HasKind         bool `json:"hasKind"`
	HasTypeText     bool `json:"hasTypeText"`
	HasTypeHashes   bool `json:"hasTypeHashes"`
	HasTypeExpr     bool `json:"hasTypeExpr"`
	HasBody         bool `json:"hasBody"`
	HasDependencies bool `json:"hasDependencies"`
	HasAxioms       bool `json:"hasAxioms"`
	HasTrustFlags   bool `json:"hasTrustFlags"`
	HasProvenance   bool `json:"hasProvenance"`
}

// RecordPresence records which evidence classes were explicitly present on a
// single [Record]. Unlike snapshot-level [Capabilities], it prevents evidence
// present on one row from masking omitted fields on another row in mixed
// snapshots.
type RecordPresence struct {
	Kind         bool `json:"kind"`
	TypeText     bool `json:"typeText"`
	TypeHashes   bool `json:"typeHashes"`
	TypeExpr     bool `json:"typeExpr"`
	Body         bool `json:"body"`
	Dependencies bool `json:"dependencies"`
	Axioms       bool `json:"axioms"`
	TrustFlags   bool `json:"trustFlags"`
	Provenance   bool `json:"provenance"`
}

// Record holds the normalized evidence for one Lean declaration.
type Record struct {
	Module             string                 `json:"module"`
	Name               string                 `json:"name"`
	Kind               string                 `json:"kind,omitempty"`
	Type               string                 `json:"type,omitempty"`
	NormalizedType     string                 `json:"normalizedType,omitempty"`
	Universes          []string               `json:"universes,omitempty"`
	TypeExpr           []environment.Node     `json:"typeExpr,omitempty"`
	Body               []environment.Node     `json:"body,omitempty"`
	CanonicalTypeHash  string                 `json:"canonicalTypeHash,omitempty"`
	ExactTypeHash      string                 `json:"exactTypeHash,omitempty"`
	CanonicalBodyHash  string                 `json:"canonicalBodyHash,omitempty"`
	ExactBodyHash      string                 `json:"exactBodyHash,omitempty"`
	TypeUses           []string               `json:"typeUses,omitempty"`
	BodyUses           []string               `json:"bodyUses,omitempty"`
	TransitiveDeps     []string               `json:"transitiveDeps,omitempty"`
	TypeTransitiveDeps []string               `json:"typeTransitiveDeps,omitempty"`
	Axioms             []string               `json:"axioms,omitempty"`
	Unsafe             bool                   `json:"unsafe,omitempty"`
	Extern             bool                   `json:"extern,omitempty"`
	ImplementedBy      *string                `json:"implementedBy,omitempty"`
	UnsafeDeps         []string               `json:"unsafeDeps,omitempty"`
	ExternDeps         []string               `json:"externDeps,omitempty"`
	ImplementedByDeps  []string               `json:"implementedByDeps,omitempty"`
	DependencyModules  map[string]string      `json:"dependencyModules,omitempty"`
	TrueConclusion     bool                   `json:"trueConclusion,omitempty"`
	FalseHypothesis    bool                   `json:"falseHypothesis,omitempty"`
	CheckedConclusion  bool                   `json:"checkedConclusion,omitempty"`
	Provenance         environment.Provenance `json:"provenance,omitempty"`
	Presence           *RecordPresence        `json:"presence,omitempty"`
}

// Key returns the (Module, Name) primary key of r.
func (r Record) Key() Key {
	return Key{Module: r.Module, Name: r.Name}
}

// Snapshot is an indexed collection of Lean declaration records paired with
// explicit capability and limitation metadata.
type Snapshot struct {
	Schema       string       `json:"schema"`
	Format       Format       `json:"format,omitempty"`
	Source       string       `json:"source,omitempty"`
	Capabilities Capabilities `json:"capabilities"`
	Limitations  []string     `json:"limitations,omitempty"`
	Records      []Record     `json:"records"`

	byKey map[Key]int
}

// Record returns the record matching key, if present.
func (s *Snapshot) Record(key Key) (Record, bool) {
	if s == nil {
		return Record{}, false
	}
	if s.byKey != nil {
		if i, ok := s.byKey[key]; ok {
			return s.Records[i], true
		}
		return Record{}, false
	}
	for _, r := range s.Records {
		if r.Key() == key {
			return r, true
		}
	}
	return Record{}, false
}

// LoadFile opens path and parses it with [Parse].
func LoadFile(path string) (*Snapshot, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, fmt.Errorf("load snapshot %s: %w", path, err)
	}
	defer f.Close()
	return Parse(f, path)
}

// Parse reads a declaration snapshot from r, auto-detecting its format and
// validating that all (Module, Name) keys are non-empty and unique.
func Parse(r io.Reader, source string) (*Snapshot, error) {
	if r == nil {
		return nil, fmt.Errorf("parse snapshot %s: nil reader", sourceName(source))
	}
	data, err := io.ReadAll(r)
	if err != nil {
		return nil, fmt.Errorf("parse snapshot %s: %w", sourceName(source), err)
	}
	trimmed := bytes.TrimSpace(data)
	if len(trimmed) == 0 {
		return nil, fmt.Errorf("parse snapshot %s: empty input", sourceName(source))
	}

	// Try decoding as a single JSON value first (native envelope, JSON array,
	// or single-record JSON/tuple6 document).
	if single, ok := singleJSONValue(trimmed); ok {
		switch single[0] {
		case '{':
			var probe map[string]json.RawMessage
			if err := json.Unmarshal(single, &probe); err != nil {
				return nil, fmt.Errorf("parse snapshot %s: %w", sourceName(source), err)
			}
			if _, hasSchema := probe["schema"]; hasSchema {
				return parseNativeEnvelope(single, probe, source)
			}
			// Single JSON object without schema: treat as 1-record stream.
			return parseObjectRecords([]json.RawMessage{single}, source)
		case '[':
			return parseArray(single, source)
		default:
			return nil, fmt.Errorf("parse snapshot %s: unexpected JSON token %q", sourceName(source), single[0])
		}
	}

	// Otherwise parse as JSONL (one JSON value per non-empty line).
	return parseJSONL(trimmed, source)
}

// Capture opens an [environment.Session] against a built Lean project at dir,
// inspects every declaration in modules, looks up each declaration's body, and
// returns a native [Snapshot] with type and body hashes computed in Go.
func Capture(ctx context.Context, dir string, modules []string) (*Snapshot, error) {
	return CaptureWithToolchain(ctx, nil, dir, modules)
}

// CaptureWithToolchain behaves like [Capture], using tc when non-nil instead of
// resolving the project's pinned toolchain through [toolchain.Subprocess].
func CaptureWithToolchain(ctx context.Context, tc *toolchain.Toolchain, dir string, modules []string) (*Snapshot, error) {
	if strings.TrimSpace(dir) == "" {
		return nil, fmt.Errorf("capture snapshot: empty project directory")
	}
	mods, err := normalizeModules(modules)
	if err != nil {
		return nil, fmt.Errorf("capture snapshot: %w", err)
	}

	projRoot, err := toolchain.Find(dir)
	if err != nil {
		return nil, fmt.Errorf("capture snapshot: find lean toolchain: %w", err)
	}
	var resolved toolchain.Toolchain
	if tc != nil {
		if tc.Root == "" {
			return nil, fmt.Errorf("capture snapshot: empty toolchain root")
		}
		resolved = *tc
	} else {
		resolved, err = toolchain.Subprocess(ctx, projRoot)
		if err != nil {
			return nil, fmt.Errorf("capture snapshot: resolve lean toolchain: %w", err)
		}
	}
	if err := lake.Check(ctx, resolved, projRoot); err != nil {
		return nil, fmt.Errorf("capture snapshot: check lake: %w", err)
	}
	sess, err := environment.OpenSession(ctx, resolved, projRoot)
	if err != nil {
		return nil, fmt.Errorf("capture snapshot: open environment session: %w", err)
	}
	defer sess.Close()

	var records []Record
	for _, mod := range mods {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		inspections, err := sess.Inspect(ctx, mod)
		if err != nil {
			return nil, fmt.Errorf("capture snapshot: inspect module %s: %w", mod, err)
		}
		for _, insp := range inspections {
			rec := recordFromInspection(insp)
			decl, err := sess.Lookup(ctx, mod, insp.Name)
			if err != nil {
				return nil, fmt.Errorf("capture snapshot: lookup %s in %s: %w", insp.Name, mod, err)
			}
			if len(decl.Body) > 0 {
				rec.Body = decl.Body
			}
			p := RecordPresence{
				Kind:         rec.Kind != "",
				TypeText:     rec.Type != "",
				TypeHashes:   (rec.CanonicalTypeHash != "" && rec.ExactTypeHash != "") || len(rec.TypeExpr) > 0,
				TypeExpr:     len(rec.TypeExpr) > 0,
				Body:         len(rec.Body) > 0 || rec.CanonicalBodyHash != "" || rec.ExactBodyHash != "",
				Dependencies: true,
				Axioms:       true,
				TrustFlags:   true,
				Provenance:   hasProvenance(rec.Provenance),
			}
			rec.Presence = &p
			records = append(records, rec)
		}
	}

	caps := Capabilities{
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
	var lims []string
	if len(records) > 0 {
		caps, lims = summarizeRecordCapabilities(records, true)
	}
	snap := &Snapshot{
		Schema:       SnapshotSchema,
		Format:       FormatSnapshot,
		Source:       projRoot,
		Capabilities: caps,
		Limitations:  lims,
		Records:      records,
	}
	if err := finalizeSnapshot(snap, projRoot); err != nil {
		return nil, fmt.Errorf("capture snapshot: %w", err)
	}
	return snap, nil
}

func normalizeModules(modules []string) ([]string, error) {
	if len(modules) == 0 {
		return nil, fmt.Errorf("at least one module is required")
	}
	out := make([]string, 0, len(modules))
	for _, m := range modules {
		m = strings.TrimSpace(m)
		if m == "" || strings.HasPrefix(m, "-") || strings.ContainsAny(m, "/\\:") || strings.Contains(m, "..") {
			return nil, fmt.Errorf("invalid module name %q", m)
		}
		out = append(out, m)
	}
	slices.Sort(out)
	return slices.Compact(out), nil
}

func recordFromInspection(insp environment.Inspection) Record {
	return Record{
		Module:             insp.Module,
		Name:               insp.Name,
		Kind:               insp.Kind,
		Type:               insp.Type,
		NormalizedType:     insp.NormalizedType,
		Universes:          insp.Universes,
		TypeExpr:           insp.TypeExpr,
		CanonicalTypeHash:  insp.CanonicalTypeHash,
		ExactTypeHash:      insp.ExactTypeHash,
		TypeUses:           insp.TypeUses,
		BodyUses:           insp.BodyUses,
		TransitiveDeps:     insp.TransitiveDeps,
		TypeTransitiveDeps: insp.TypeTransitiveDeps,
		Axioms:             insp.Axioms,
		Unsafe:             insp.Unsafe,
		Extern:             insp.Extern,
		ImplementedBy:      insp.ImplementedBy,
		UnsafeDeps:         insp.UnsafeDeps,
		ExternDeps:         insp.ExternDeps,
		ImplementedByDeps:  insp.ImplementedByDeps,
		DependencyModules:  insp.DependencyModules,
		TrueConclusion:     insp.TrueConclusion,
		FalseHypothesis:    insp.FalseHypothesis,
		CheckedConclusion:  insp.CheckedConclusion,
		Provenance:         insp.Provenance,
	}
}

func singleJSONValue(data []byte) ([]byte, bool) {
	dec := json.NewDecoder(bytes.NewReader(data))
	var raw json.RawMessage
	if err := dec.Decode(&raw); err != nil {
		return nil, false
	}
	// Ensure no trailing non-whitespace tokens remain.
	var extra json.RawMessage
	if err := dec.Decode(&extra); err != io.EOF {
		return nil, false
	}
	return bytes.TrimSpace(raw), true
}

func parseNativeEnvelope(raw []byte, fields map[string]json.RawMessage, source string) (*Snapshot, error) {
	var snap Snapshot
	if err := json.Unmarshal(raw, &snap); err != nil {
		return nil, fmt.Errorf("parse snapshot %s: %w", sourceName(source), err)
	}
	if snap.Schema != SnapshotSchema {
		return nil, fmt.Errorf("parse snapshot %s: unsupported schema %q (want %q)", sourceName(source), snap.Schema, SnapshotSchema)
	}
	if snap.Format == "" {
		snap.Format = FormatSnapshot
	}
	if snap.Source == "" {
		snap.Source = source
	}
	if _, hasCaps := fields["capabilities"]; !hasCaps {
		if rawRecsJSON, ok := fields["records"]; ok {
			var rawRecs []json.RawMessage
			if err := json.Unmarshal(rawRecsJSON, &rawRecs); err == nil && len(rawRecs) == len(snap.Records) {
				for i, rawRec := range rawRecs {
					if snap.Records[i].Presence != nil {
						continue
					}
					var obj map[string]json.RawMessage
					if err := json.Unmarshal(rawRec, &obj); err == nil {
						p := recordPresenceFromObject(obj, snap.Records[i])
						snap.Records[i].Presence = &p
					}
				}
			}
		}
		caps, lims := summarizeRecordCapabilities(snap.Records, false)
		snap.Capabilities = caps
		snap.Limitations = append(snap.Limitations, lims...)
	}
	if snap.Capabilities.HasTypeExpr {
		snap.Capabilities.HasTypeHashes = true
	}
	if err := finalizeSnapshot(&snap, source); err != nil {
		return nil, err
	}
	return &snap, nil
}

func parseArray(raw []byte, source string) (*Snapshot, error) {
	var elems []json.RawMessage
	if err := json.Unmarshal(raw, &elems); err != nil {
		return nil, fmt.Errorf("parse snapshot %s: %w", sourceName(source), err)
	}
	if len(elems) == 0 {
		snap := &Snapshot{
			Schema:      SnapshotSchema,
			Source:      source,
			Limitations: []string{"empty snapshot array; record capabilities could not be inferred"},
			Records:     []Record{},
		}
		if err := finalizeSnapshot(snap, source); err != nil {
			return nil, err
		}
		return snap, nil
	}
	first := bytes.TrimSpace(elems[0])
	if len(first) == 0 {
		return nil, fmt.Errorf("parse snapshot %s: empty array element", sourceName(source))
	}
	switch first[0] {
	case '"':
		// Single 6-tuple row encoded as a standalone JSON array.
		return parseTuple6Rows([]json.RawMessage{raw}, source)
	case '[':
		return parseTuple6Rows(elems, source)
	case '{':
		return parseObjectRecords(elems, source)
	default:
		return nil, fmt.Errorf("parse snapshot %s: unsupported array element starting with %q", sourceName(source), first[0])
	}
}

func parseJSONL(data []byte, source string) (*Snapshot, error) {
	lines := bytes.Split(data, []byte("\n"))
	var (
		rows        []json.RawMessage
		lineNumbers []int
		firstKind   byte
	)
	for i, rawLine := range lines {
		line := bytes.TrimSpace(rawLine)
		if len(line) == 0 {
			continue
		}
		if firstKind == 0 {
			firstKind = line[0]
		} else if line[0] != firstKind {
			return nil, fmt.Errorf("parse snapshot %s line %d: mixed JSONL record kinds", sourceName(source), i+1)
		}
		rows = append(rows, json.RawMessage(line))
		lineNumbers = append(lineNumbers, i+1)
	}
	if len(rows) == 0 {
		return nil, fmt.Errorf("parse snapshot %s: empty input", sourceName(source))
	}
	switch firstKind {
	case '[':
		return parseTuple6Lines(rows, lineNumbers, source)
	case '{':
		return parseObjectLines(rows, lineNumbers, source)
	default:
		return nil, fmt.Errorf("parse snapshot %s line %d: unexpected JSONL token %q", sourceName(source), lineNumbers[0], firstKind)
	}
}

func parseTuple6Rows(rows []json.RawMessage, source string) (*Snapshot, error) {
	lineNumbers := make([]int, len(rows))
	for i := range rows {
		lineNumbers[i] = i + 1
	}
	return parseTuple6Lines(rows, lineNumbers, source)
}

func parseTuple6Lines(rows []json.RawMessage, lineNumbers []int, source string) (*Snapshot, error) {
	records := make([]Record, 0, len(rows))
	allHaveHashes := len(rows) > 0
	for i, raw := range rows {
		var elems []json.RawMessage
		if err := json.Unmarshal(raw, &elems); err != nil {
			return nil, fmt.Errorf("parse snapshot %s line %d: %w", sourceName(source), lineNumbers[i], err)
		}
		if len(elems) != 6 {
			return nil, fmt.Errorf("parse snapshot %s line %d: expected 6-tuple array, got %d elements", sourceName(source), lineNumbers[i], len(elems))
		}
		var tuple [6]string
		for j, el := range elems {
			if err := json.Unmarshal(el, &tuple[j]); err != nil {
				return nil, fmt.Errorf("parse snapshot %s line %d element %d: expected string: %w", sourceName(source), lineNumbers[i], j, err)
			}
		}
		if tuple[0] == "" || tuple[1] == "" {
			return nil, fmt.Errorf("parse snapshot %s line %d: empty module or declaration name", sourceName(source), lineNumbers[i])
		}
		if tuple[3] == "" || tuple[4] == "" {
			allHaveHashes = false
		}
		records = append(records, Record{
			Module:            tuple[0],
			Name:              tuple[1],
			Type:              tuple[2],
			CanonicalTypeHash: tuple[3],
			ExactTypeHash:     tuple[4],
			Provenance: environment.Provenance{
				BuildSHA256: tuple[5],
			},
			Presence: &RecordPresence{
				Kind:         false,
				TypeText:     tuple[2] != "",
				TypeHashes:   tuple[3] != "" && tuple[4] != "",
				TypeExpr:     false,
				Body:         false,
				Dependencies: false,
				Axioms:       false,
				TrustFlags:   false,
				Provenance:   tuple[5] != "",
			},
		})
	}

	snap := &Snapshot{
		Schema: SnapshotSchema,
		Format: FormatTuple6,
		Source: source,
		Capabilities: Capabilities{
			HasKind:         false,
			HasTypeText:     true,
			HasTypeHashes:   allHaveHashes,
			HasTypeExpr:     false,
			HasBody:         false,
			HasDependencies: false,
			HasAxioms:       false,
			HasTrustFlags:   false,
			HasProvenance:   true,
		},
		Limitations: []string{
			"tuple6-jsonl snapshot omits kind",
			"tuple6-jsonl snapshot omits typeExpr",
			"tuple6-jsonl snapshot omits body and body hashes",
			"tuple6-jsonl snapshot omits dependencies (typeUses, bodyUses, transitiveDeps, typeTransitiveDeps)",
			"tuple6-jsonl snapshot omits axioms",
			"tuple6-jsonl snapshot omits trust flags (unsafe, extern, implementedBy, vacuity)",
			"tuple6-jsonl provenance is limited to project-local buildSHA256 (toolchain, root, querySHA256, and external deps unavailable)",
		},
		Records: records,
	}
	if !allHaveHashes {
		snap.Limitations = append(snap.Limitations, "tuple6-jsonl snapshot has one or more rows with empty type hashes")
	}
	if err := finalizeSnapshot(snap, source); err != nil {
		return nil, err
	}
	return snap, nil
}

func parseObjectRecords(rows []json.RawMessage, source string) (*Snapshot, error) {
	lineNumbers := make([]int, len(rows))
	for i := range rows {
		lineNumbers[i] = i + 1
	}
	return parseObjectLines(rows, lineNumbers, source)
}

func parseObjectLines(rows []json.RawMessage, lineNumbers []int, source string) (*Snapshot, error) {
	keyUnion := make(map[string]bool)
	records := make([]Record, 0, len(rows))

	for i, raw := range rows {
		var obj map[string]json.RawMessage
		if err := json.Unmarshal(raw, &obj); err != nil {
			return nil, fmt.Errorf("parse snapshot %s line %d: %w", sourceName(source), lineNumbers[i], err)
		}
		for k := range obj {
			keyUnion[k] = true
		}
		var rec Record
		if err := json.Unmarshal(raw, &rec); err != nil {
			return nil, fmt.Errorf("parse snapshot %s line %d: %w", sourceName(source), lineNumbers[i], err)
		}
		if rec.Module == "" || rec.Name == "" {
			return nil, fmt.Errorf("parse snapshot %s line %d: missing module or name", sourceName(source), lineNumbers[i])
		}
		p := recordPresenceFromObject(obj, rec)
		rec.Presence = &p
		records = append(records, rec)
	}

	format, caps, lims, err := classifyObjectSnapshot(keyUnion, records)
	if err != nil {
		return nil, fmt.Errorf("parse snapshot %s: %w", sourceName(source), err)
	}
	snap := &Snapshot{
		Schema:       SnapshotSchema,
		Format:       format,
		Source:       source,
		Capabilities: caps,
		Limitations:  lims,
		Records:      records,
	}
	if err := finalizeSnapshot(snap, source); err != nil {
		return nil, err
	}
	return snap, nil
}

func isNonNullJSON(raw json.RawMessage) bool {
	trimmed := bytes.TrimSpace(raw)
	return len(trimmed) > 0 && !bytes.Equal(trimmed, []byte("null"))
}

func hasNonNullKey(obj map[string]json.RawMessage, keys ...string) bool {
	for _, k := range keys {
		if raw, ok := obj[k]; ok && isNonNullJSON(raw) {
			return true
		}
	}
	return false
}

func recordPresenceFromObject(obj map[string]json.RawMessage, rec Record) RecordPresence {
	hasTypeExpr := hasNonNullKey(obj, "typeExpr") && len(rec.TypeExpr) > 0
	hasTypeHashes := hasTypeExpr ||
		(hasNonNullKey(obj, "canonicalTypeHash") && rec.CanonicalTypeHash != "" &&
			hasNonNullKey(obj, "exactTypeHash") && rec.ExactTypeHash != "")
	hasBody := (hasNonNullKey(obj, "body") && len(rec.Body) > 0) ||
		(hasNonNullKey(obj, "canonicalBodyHash") && rec.CanonicalBodyHash != "") ||
		(hasNonNullKey(obj, "exactBodyHash") && rec.ExactBodyHash != "")

	return RecordPresence{
		Kind:         hasNonNullKey(obj, "kind") && rec.Kind != "",
		TypeText:     hasNonNullKey(obj, "type") && rec.Type != "",
		TypeHashes:   hasTypeHashes,
		TypeExpr:     hasTypeExpr,
		Body:         hasBody,
		Dependencies: hasNonNullKey(obj, "typeUses", "bodyUses", "transitiveDeps", "typeTransitiveDeps"),
		Axioms:       hasNonNullKey(obj, "axioms"),
		TrustFlags: hasNonNullKey(obj,
			"unsafe", "extern", "implementedBy",
			"unsafeDeps", "externDeps", "implementedByDeps",
			"trueConclusion", "falseHypothesis", "checkedConclusion",
		),
		Provenance: hasNonNullKey(obj, "provenance") && hasProvenance(rec.Provenance),
	}
}

func classifyObjectSnapshot(keys map[string]bool, records []Record) (Format, Capabilities, []string, error) {
	hasInspOnly := keys["canonicalTypeHash"] || keys["exactTypeHash"] ||
		keys["transitiveDeps"] || keys["typeTransitiveDeps"] ||
		keys["unsafeDeps"] || keys["externDeps"] || keys["implementedByDeps"] ||
		keys["normalizedType"] || keys["dependencyModules"] ||
		keys["trueConclusion"] || keys["falseHypothesis"] || keys["checkedConclusion"]
	hasBodyField := keys["body"] || keys["canonicalBodyHash"] || keys["exactBodyHash"]
	hasDeclField := hasBodyField || keys["users"] || keys["typeExpr"] ||
		keys["typeUses"] || keys["bodyUses"] || keys["universes"] ||
		keys["unsafe"] || keys["extern"] || keys["implementedBy"]
	hasSummaryCore := keys["name"] && keys["module"] && (keys["kind"] || keys["type"] || keys["axioms"])

	switch {
	case hasInspOnly && hasBodyField:
		caps, lims := summarizeRecordCapabilities(records, true)
		return FormatSnapshot, caps, lims, nil

	case hasInspOnly:
		caps, lims := summarizeRecordCapabilities(records, false)
		lims = append(lims, "environment-inspection snapshot omits declaration bodies and body hashes")
		if !caps.HasTypeExpr {
			lims = append(lims, "environment-inspection snapshot omits typeExpr AST nodes")
		}
		return FormatInspection, caps, lims, nil

	case hasDeclField:
		caps, lims := summarizeRecordCapabilities(records, hasBodyField)
		if !caps.HasBody {
			lims = append(lims, "environment-declaration snapshot omits declaration bodies")
		}
		if !caps.HasTypeHashes {
			lims = append(lims, "environment-declaration snapshot lacks typeExpr and type hashes")
		}
		return FormatDeclaration, caps, lims, nil

	case hasSummaryCore:
		caps, lims := summarizeRecordCapabilities(records, false)
		lims = append(lims,
			"environment-summary snapshot omits typeExpr and type hashes",
			"environment-summary snapshot omits declaration bodies and body hashes",
			"environment-summary snapshot omits dependencies (typeUses, bodyUses, transitiveDeps, typeTransitiveDeps)",
			"environment-summary snapshot omits trust flags (unsafe, extern, implementedBy, vacuity)",
		)
		return FormatSummary, caps, lims, nil

	default:
		return "", Capabilities{}, nil, fmt.Errorf("unrecognized declaration object format")
	}
}

func summarizeRecordCapabilities(records []Record, formatHasBody bool) (Capabilities, []string) {
	if len(records) == 0 {
		return Capabilities{}, nil
	}
	allKind, anyKind := true, false
	allTypeText, anyTypeText := true, false
	allTypeHashes, anyTypeHashes := true, false
	allTypeExpr, anyTypeExpr := true, false
	anyNeedsBody, allNeedingHaveBody, anyHasBody := false, true, false
	allDeps, anyDeps := true, false
	allAxioms, anyAxioms := true, false
	allTrust, anyTrust := true, false
	allProv := true

	for _, r := range records {
		var p RecordPresence
		if r.Presence != nil {
			p = *r.Presence
		} else {
			p = RecordPresence{
				Kind:         r.Kind != "",
				TypeText:     r.Type != "",
				TypeHashes:   len(r.TypeExpr) > 0 || (r.CanonicalTypeHash != "" && r.ExactTypeHash != ""),
				TypeExpr:     len(r.TypeExpr) > 0,
				Body:         len(r.Body) > 0 || r.CanonicalBodyHash != "" || r.ExactBodyHash != "",
				Dependencies: r.TypeUses != nil || r.BodyUses != nil || r.TransitiveDeps != nil || r.TypeTransitiveDeps != nil,
				Axioms:       r.Axioms != nil,
				TrustFlags:   r.Unsafe || r.Extern || r.ImplementedBy != nil || len(r.UnsafeDeps) > 0 || len(r.ExternDeps) > 0 || len(r.ImplementedByDeps) > 0 || r.TrueConclusion || r.FalseHypothesis || r.CheckedConclusion,
				Provenance:   hasProvenance(r.Provenance),
			}
		}

		if p.Kind {
			anyKind = true
		} else {
			allKind = false
		}
		if p.TypeText {
			anyTypeText = true
		} else {
			allTypeText = false
		}
		if p.TypeExpr {
			anyTypeExpr = true
			p.TypeHashes = true
		} else {
			allTypeExpr = false
		}
		if p.TypeHashes {
			anyTypeHashes = true
		} else {
			allTypeHashes = false
		}
		if p.Body {
			anyHasBody = true
		}
		if expectsBody(r.Kind) || !p.Kind {
			anyNeedsBody = true
			if !p.Body {
				allNeedingHaveBody = false
			}
		}
		if p.Dependencies {
			anyDeps = true
		} else {
			allDeps = false
		}
		if p.Axioms {
			anyAxioms = true
		} else {
			allAxioms = false
		}
		if p.TrustFlags {
			anyTrust = true
		} else {
			allTrust = false
		}
		if !p.Provenance {
			allProv = false
		}
	}

	hasBody := formatHasBody || anyHasBody
	if anyNeedsBody {
		hasBody = allNeedingHaveBody
	}
	caps := Capabilities{
		HasKind:         allKind,
		HasTypeText:     allTypeText,
		HasTypeHashes:   allTypeHashes,
		HasTypeExpr:     allTypeExpr,
		HasBody:         hasBody,
		HasDependencies: allDeps,
		HasAxioms:       allAxioms,
		HasTrustFlags:   allTrust,
		HasProvenance:   allProv,
	}

	var mixed []string
	if anyAxioms && !caps.HasAxioms {
		mixed = append(mixed, "axioms")
	}
	if anyHasBody && !caps.HasBody {
		mixed = append(mixed, "body")
	}
	if anyDeps && !caps.HasDependencies {
		mixed = append(mixed, "dependencies")
	}
	if anyKind && !caps.HasKind {
		mixed = append(mixed, "kind")
	}
	if anyTrust && !caps.HasTrustFlags {
		mixed = append(mixed, "trust_flags")
	}
	if anyTypeHashes && !caps.HasTypeHashes {
		mixed = append(mixed, "type_hashes")
	}
	if anyTypeText && !caps.HasTypeText {
		mixed = append(mixed, "type")
	}
	if anyTypeExpr && !caps.HasTypeExpr {
		// Only note missing typeExpr if type_hashes are not uniformly covered.
		if !caps.HasTypeHashes && !slices.Contains(mixed, "type_hashes") {
			mixed = append(mixed, "type_hashes")
		}
	}
	mixed = sortCompact(mixed)
	var lims []string
	if len(mixed) > 0 {
		lims = append(lims, fmt.Sprintf("snapshot has mixed per-record coverage; one or more records omit %s", strings.Join(mixed, ", ")))
	}
	return caps, lims
}

func hasProvenance(p environment.Provenance) bool {
	return p.BuildSHA256 != "" || p.QuerySHA256 != "" || p.Root != "" ||
		p.Toolchain.Release != "" || p.Toolchain.Revision != "" || p.Toolchain.Digest != ""
}

func finalizeSnapshot(s *Snapshot, source string) error {
	if s.Schema == "" {
		s.Schema = SnapshotSchema
	}
	if s.Records == nil {
		s.Records = []Record{}
	}
	for i := range s.Records {
		if err := normalizeRecord(&s.Records[i]); err != nil {
			return fmt.Errorf("parse snapshot %s: %w", sourceName(source), err)
		}
	}
	slices.SortFunc(s.Records, compareRecords)
	index := make(map[Key]int, len(s.Records))
	for i, r := range s.Records {
		k := r.Key()
		if _, dup := index[k]; dup {
			return fmt.Errorf("parse snapshot %s: duplicate declaration key %s", sourceName(source), k)
		}
		index[k] = i
	}
	s.byKey = index
	s.Limitations = sortCompact(s.Limitations)
	return nil
}

func normalizeRecord(r *Record) error {
	if r.Module == "" || r.Name == "" {
		return fmt.Errorf("declaration record missing module (%q) or name (%q)", r.Module, r.Name)
	}
	if r.Type != "" && r.NormalizedType == "" {
		r.NormalizedType = environment.NormalizeType(r.Type)
	}
	if len(r.TypeExpr) > 0 {
		if r.CanonicalTypeHash == "" {
			h, err := environment.CanonicalTypeHash(r.Universes, r.TypeExpr)
			if err != nil {
				return fmt.Errorf("canonical type hash for %s: %w", r.Key(), err)
			}
			r.CanonicalTypeHash = h
		}
		if r.ExactTypeHash == "" {
			h, err := environment.ExactTypeHash(r.Universes, r.TypeExpr)
			if err != nil {
				return fmt.Errorf("exact type hash for %s: %w", r.Key(), err)
			}
			r.ExactTypeHash = h
		}
	}
	if len(r.Body) > 0 {
		if r.CanonicalBodyHash == "" {
			h, err := environment.CanonicalTypeHash(r.Universes, r.Body)
			if err != nil {
				return fmt.Errorf("canonical body hash for %s: %w", r.Key(), err)
			}
			r.CanonicalBodyHash = h
		}
		if r.ExactBodyHash == "" {
			h, err := environment.ExactTypeHash(r.Universes, r.Body)
			if err != nil {
				return fmt.Errorf("exact body hash for %s: %w", r.Key(), err)
			}
			r.ExactBodyHash = h
		}
	}
	if r.Presence != nil {
		p := *r.Presence
		if len(r.TypeExpr) > 0 && r.CanonicalTypeHash != "" && r.ExactTypeHash != "" {
			p.TypeExpr = true
			p.TypeHashes = true
		}
		if len(r.Body) > 0 && (r.CanonicalBodyHash != "" || r.ExactBodyHash != "") {
			p.Body = true
		}
		r.Presence = &p
	}
	r.TypeUses = sortCompactCopy(r.TypeUses)
	r.BodyUses = sortCompactCopy(r.BodyUses)
	r.TransitiveDeps = sortCompactCopy(r.TransitiveDeps)
	r.TypeTransitiveDeps = sortCompactCopy(r.TypeTransitiveDeps)
	r.Axioms = sortCompactCopy(r.Axioms)
	r.UnsafeDeps = sortCompactCopy(r.UnsafeDeps)
	r.ExternDeps = sortCompactCopy(r.ExternDeps)
	r.ImplementedByDeps = sortCompactCopy(r.ImplementedByDeps)
	return nil
}

func compareRecords(a, b Record) int {
	return cmp.Or(cmp.Compare(a.Module, b.Module), cmp.Compare(a.Name, b.Name))
}

func compareKeys(a, b Key) int {
	return cmp.Or(cmp.Compare(a.Module, b.Module), cmp.Compare(a.Name, b.Name))
}

func sortCompact(in []string) []string {
	if len(in) == 0 {
		return nil
	}
	out := slices.Clone(in)
	slices.Sort(out)
	return slices.Compact(out)
}

func sortCompactCopy(in []string) []string {
	if in == nil {
		return nil
	}
	if len(in) == 0 {
		return []string{}
	}
	out := slices.Clone(in)
	slices.Sort(out)
	return slices.Compact(out)
}

func sourceName(source string) string {
	if source == "" {
		return "<input>"
	}
	return source
}
