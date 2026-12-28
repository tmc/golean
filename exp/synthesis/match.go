package synthesis

import (
	"context"
	_ "embed"
	"encoding/json"
	"fmt"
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
	if len(q.Imports) == 0 {
		q.Imports = []string{"Init"}
	} else {
		q.Imports = slices.Clone(q.Imports)
	}
	for _, s := range append([]string{q.Module, q.Theorem, q.Expected}, q.Imports...) {
		if strings.TrimSpace(s) == "" || !utf8.ValidString(s) || strings.ContainsRune(s, 0) {
			return Match{}, fmt.Errorf("invalid proposition input")
		}
	}
	seen := map[string]bool{q.Module: true}
	for _, mod := range q.Imports {
		if seen[mod] {
			return Match{}, fmt.Errorf("self or duplicate import %q", mod)
		}
		seen[mod] = true
	}
	req := request{Modules: append([]string{q.Module}, q.Imports...), Match: &q}
	m := Match{Proposition: q}
	err := run(ctx, dir, req, func(d *json.Decoder, p project, count int) error {
		var row struct {
			DefEq               *bool
			Statement, Expected Expr
			Paths               map[string]string
			Axioms              []string
		}
		if err := d.Decode(&row); err != nil {
			return err
		}
		if count != 1 || row.DefEq == nil || row.Axioms == nil {
			return fmt.Errorf("incomplete theorem comparison")
		}
		for _, mod := range req.Modules {
			if row.Paths[mod] == "" {
				return fmt.Errorf("missing module %q", mod)
			}
		}
		m.DefEq, m.Axioms, m.Provenance = *row.DefEq, row.Axioms, p.provenance
		var err error
		m.StatementID, err = row.Statement.ID(0)
		if err != nil {
			return err
		}
		m.ExpectedID, err = row.Expected.ID(0)
		if err != nil {
			return err
		}
		m.Modules, err = projectModules(p, row.Paths)
		if err != nil {
			return err
		}
		if m.Modules[q.Module] == "" {
			return fmt.Errorf("theorem module %q outside project", q.Module)
		}
		return nil
	})
	if err != nil {
		return Match{}, err
	}
	return m, nil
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
