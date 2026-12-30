package synthesis

import (
	"context"
	_ "embed"
	"encoding/json"
	"fmt"
	"maps"
	"path/filepath"
	"slices"
	"strings"
	"unicode/utf8"
)

//go:embed match.lean
var matcher string

// Proposition compares Theorem, defined in Module, with an independent Lean
// term Expected. Imports are trusted modules for elaborating Expected (default
// Init). They must be imported by Module and must not import Module.
type Proposition struct {
	Module   string   `json:"module"`
	Theorem  string   `json:"theorem"`
	Imports  []string `json:"imports"`
	Expected string   `json:"expected"`
}

// Match records a kernel comparison. StatementID and ExpectedID identify
// the two expressions before reduction, so they can differ even when DefEq
// is true. Modules maps project module names to resolved .olean paths relative
// to the project root. The toolchain identity covers the selected release.
type Match struct {
	Proposition Proposition       `json:"proposition"`
	DefEq       bool              `json:"defEq"`
	StatementID string            `json:"statementID"`
	ExpectedID  string            `json:"expectedID"`
	Modules     map[string]string `json:"modules"`
	Axioms      []string          `json:"axioms"`
	Provenance  Provenance        `json:"provenance"`
}

// MatchProposition checks definitional equality of a compiled monomorphic
// theorem's type and an independently elaborated proposition. A mismatch
// returns DefEq false and no error. It neither replays the proof nor applies
// an axiom policy. A theorem using sorry can match.
//
// Expected must type-check using the original imports alone. If elaborating
// an inline match introduces a fresh auxiliary declaration, the check returns
// an error and a zero Match. Define the predicate in a trusted import instead.
//
// Use a trusted, freshly built Lake project with a pinned lean-toolchain.
// Lake, Imports and Expected can execute code. All compiled modules outside
// the toolchain must reside under the project root. Serialize builds with
// checks and compare returned provenance with independently pinned inputs.
func MatchProposition(ctx context.Context, dir string, q Proposition) (Match, error) {
	rows, err := MatchPropositions(ctx, dir, []Proposition{q})
	if err != nil {
		return Match{}, err
	}
	return rows[0], nil
}

// MatchPropositions compares a nonempty batch in request order. All requests
// must use the same module and ordered imports. Each expected proposition
// elaborates in the same trusted environment before the candidate is loaded.
// A mismatch is a result with DefEq false. Any error discards the batch.
// The trust and policy requirements of [MatchProposition] apply.
func MatchPropositions(ctx context.Context, dir string, queries []Proposition) ([]Match, error) {
	if len(queries) == 0 {
		return nil, fmt.Errorf("empty proposition batch")
	}
	qs := slices.Clone(queries)
	for i := range qs {
		q := &qs[i]
		if len(q.Imports) == 0 {
			q.Imports = []string{"Init"}
		} else {
			q.Imports = slices.Clone(q.Imports)
		}
		for _, s := range append([]string{q.Module, q.Theorem, q.Expected}, q.Imports...) {
			if strings.TrimSpace(s) == "" || !utf8.ValidString(s) || strings.ContainsRune(s, 0) {
				return nil, fmt.Errorf("invalid proposition input")
			}
		}
		seen := map[string]bool{q.Module: true}
		for _, mod := range q.Imports {
			if seen[mod] {
				return nil, fmt.Errorf("self or duplicate import %q", mod)
			}
			seen[mod] = true
		}

		if q.Module != qs[0].Module || !slices.Equal(q.Imports, qs[0].Imports) {
			return nil, fmt.Errorf("proposition %d: different module or imports", i)
		}
	}
	req := request{Modules: append([]string{qs[0].Module}, qs[0].Imports...), Matches: qs}
	results := make([]Match, len(qs))
	err := run(ctx, dir, req, func(d *json.Decoder, p project, count int) error {
		if count != len(qs) {
			return fmt.Errorf("got %d comparisons, want %d", count, len(qs))
		}
		var paths map[string]string
		if err := d.Decode(&paths); err != nil {
			return err
		}
		for _, mod := range req.Modules {
			if paths[mod] == "" {
				return fmt.Errorf("missing module %q", mod)
			}
		}
		modules, err := projectModules(p, paths)
		if err != nil {
			return err
		}
		if modules[qs[0].Module] == "" {
			return fmt.Errorf("theorem module %q outside project", qs[0].Module)
		}
		for i, q := range qs {
			if err := ctx.Err(); err != nil {
				return err
			}
			var row struct {
				Index               *int
				Theorem             string
				DefEq               *bool
				Statement, Expected Expr
				Axioms              []string
			}
			if err := d.Decode(&row); err != nil {
				return err
			}
			if row.Index == nil || *row.Index != i || row.Theorem != q.Theorem || row.DefEq == nil || row.Axioms == nil {
				return fmt.Errorf("incomplete or mismatched theorem comparison %d", i)
			}
			m := Match{Proposition: q, DefEq: *row.DefEq, Axioms: row.Axioms, Provenance: p.provenance, Modules: maps.Clone(modules)}
			m.StatementID, err = row.Statement.ID(0)
			if err != nil {
				return err
			}
			m.ExpectedID, err = row.Expected.ID(0)
			if err != nil {
				return err
			}
			results[i] = m
		}
		return nil
	})
	if err != nil {
		return nil, err
	}
	return results, nil
}

// The project snapshot cannot identify dependencies in sibling checkouts.
func projectModules(p project, paths map[string]string) (map[string]string, error) {
	root, err := filepath.EvalSymlinks(p.root)
	if err != nil {
		return nil, err
	}
	std, err := filepath.EvalSymlinks(filepath.Join(p.tc.Root, "lib", "lean"))
	if err != nil {
		return nil, err
	}
	modules := make(map[string]string)
	for name, path := range paths {
		if rel, err := filepath.Rel(std, path); err == nil && filepath.IsLocal(rel) {
			continue
		}
		rel, err := filepath.Rel(root, path)
		if err != nil || !filepath.IsLocal(rel) || !strings.HasSuffix(rel, ".olean") || strings.Contains("/"+filepath.ToSlash(rel), "/.git/") {
			return nil, fmt.Errorf("module %s outside project snapshot: %s", name, path)
		}
		modules[name] = filepath.ToSlash(rel)
	}
	return modules, nil
}
