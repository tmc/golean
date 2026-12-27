// Package environment inspects declarations in a built Lean module.
// Importing a module runs initializers. Only query trusted projects.
package environment

import (
	"bytes"
	"context"
	"crypto/rand"
	_ "embed"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"time"

	"github.com/tmc/golean/internal/leanquery"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
	"github.com/tmc/golean/worker"
)

//go:embed query.lean
var querySource string

var source = []byte(leanquery.Prelude + querySource)

// Node is one Lean expression. Args indexes earlier nodes in the same
// slice. The last node is the root. Bound variables use de Bruijn indices.
type Node struct {
	Kind  string `json:"kind"`
	Value string `json:"value"`
	Args  []int  `json:"args"`
	// Constant is the name alone, independent of the printed levels in Value.
	Constant string `json:"constant,omitempty"`
	// CanonicalLevels holds the sort level or constant levels after positional
	// universe substitution by Lean. Value retains the original spelling.
	CanonicalLevels string `json:"canonicalLevels,omitempty"`
}

// Declaration describes one constant. TypeUses and BodyUses are direct
// edges. Users are direct reverse edges in the imported environment.
// Axioms are transitive. An unavailable body is nil.
type Declaration struct {
	Name          string   `json:"name"`
	Module        string   `json:"module"`
	Kind          string   `json:"kind"`
	Type          string   `json:"type"`
	Universes     []string `json:"universes"`
	TypeExpr      []Node   `json:"typeExpr"`
	Body          []Node   `json:"body"`
	TypeUses      []string `json:"typeUses"`
	BodyUses      []string `json:"bodyUses"`
	Users         []string `json:"users"`
	Axioms        []string `json:"axioms"`
	Unsafe        bool     `json:"unsafe"`
	Extern        bool     `json:"extern"`
	ImplementedBy *string  `json:"implementedBy"`
}

// Lookup reads a fully qualified declaration visible from module.
func Lookup(ctx context.Context, dir, module, name string) (*Declaration, error) {
	if name == "" {
		return nil, fmt.Errorf("empty declaration name")
	}
	var d Declaration
	if err := query(ctx, dir, module, &d, "lookup", name); err != nil {
		return nil, err
	}
	if d.Name != name || d.Kind == "" || len(d.TypeExpr) == 0 || d.Axioms == nil {
		return nil, fmt.Errorf("incomplete declaration for %q", name)
	}
	return &d, nil
}

// List returns the sorted, non-internal declarations defined in module.
func List(ctx context.Context, dir, module string) ([]string, error) {
	var r struct{ Names []string }
	if err := query(ctx, dir, module, &r, "list"); err != nil {
		return nil, err
	}
	if r.Names == nil {
		return nil, fmt.Errorf("missing declaration list")
	}
	return r.Names, nil
}

// Summary describes a declaration and its transitive axioms.
type Summary struct {
	Name   string   `json:"name"`
	Module string   `json:"module"`
	Kind   string   `json:"kind"`
	Type   string   `json:"type"`
	Axioms []string `json:"axioms"`
}

// Summarize reads declarations in request order with one module import.
// It omits proof bodies and reverse dependencies. Any missing name fails
// the whole request.
func Summarize(ctx context.Context, dir, module string, names ...string) ([]Summary, error) {
	if len(names) == 0 {
		return nil, fmt.Errorf("no declarations requested")
	}
	for _, name := range names {
		if name == "" {
			return nil, fmt.Errorf("empty declaration name")
		}
	}
	var rows []Summary
	if err := query(ctx, dir, module, &rows, "summary", names...); err != nil {
		return nil, err
	}
	if len(rows) != len(names) {
		return nil, fmt.Errorf("got %d summaries for %d declarations", len(rows), len(names))
	}
	for i, row := range rows {
		if row.Name != names[i] || row.Module == "" || row.Kind == "" || row.Type == "" || row.Axioms == nil {
			return nil, fmt.Errorf("incomplete summary for %q", names[i])
		}
	}
	return rows, nil
}

func query(ctx context.Context, dir, module string, v any, mode string, names ...string) error {
	ctx, cancel := context.WithTimeout(ctx, 3*time.Minute)
	defer cancel()
	root, err := toolchain.Find(dir)
	if err != nil {
		return err
	}
	tc, err := toolchain.Subprocess(ctx, root)
	if err != nil {
		return err
	}
	if err := lake.Check(ctx, tc, root); err != nil {
		return err
	}
	tmp, err := os.MkdirTemp("", "golean-query-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(tmp)
	path := filepath.Join(tmp, "Query.lean")
	if err := os.WriteFile(path, source, 0600); err != nil {
		return err
	}
	args := []string{"env", "lean", "--run", path, module, mode}
	cmd := lake.Command(ctx, tc, root, append(args, names...)...)
	nonce := rand.Text()
	data, err := worker.Run(ctx, cmd, []byte(nonce+"\n"), 64<<20)
	if err != nil {
		return fmt.Errorf("query %s: %w", module, err)
	}
	return decode(data, nonce, v)
}

func decode(data []byte, nonce string, v any) error {
	var found []byte
	for line := range bytes.SplitSeq(data, []byte("\n")) {
		if rest, ok := bytes.CutPrefix(line, []byte("query "+nonce+" ")); ok {
			if found != nil {
				return fmt.Errorf("duplicate query response")
			}
			found = rest
		}
	}
	if found == nil {
		return fmt.Errorf("missing query response")
	}
	return json.Unmarshal(found, v)
}

// AxiomPrelude returns Lean source for audit scripts. It imports Lean and
// defines GoLean.dependencies and GoLean.axioms in MetaM. Both take a Name
// and return an Array Name. Place any other imports before the prelude.
// The walk reports dependencies, without deciding which axioms to trust.
func AxiomPrelude() string {
	return leanquery.Prelude
}
