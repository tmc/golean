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

	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
	"github.com/tmc/golean/worker"
)

//go:embed query.lean
var source []byte

// Node is one Lean expression. Args indexes earlier nodes in the same
// slice. The last node is the root. Bound variables use de Bruijn indices.
type Node struct {
	Kind  string `json:"kind"`
	Value string `json:"value"`
	Args  []int  `json:"args"`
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
	if err := query(ctx, dir, module, name, &d); err != nil {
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
	if err := query(ctx, dir, module, "", &r); err != nil {
		return nil, err
	}
	if r.Names == nil {
		return nil, fmt.Errorf("missing declaration list")
	}
	return r.Names, nil
}

func query(ctx context.Context, dir, module, name string, v any) error {
	ctx, cancel := context.WithTimeout(ctx, 3*time.Minute)
	defer cancel()
	root, err := toolchain.Find(dir)
	if err != nil {
		return err
	}
	tc, err := toolchain.Project(ctx, root)
	if err != nil {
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
	cmd := lake.Command(ctx, tc, root, "env", "lean", "--run", path, module, name)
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
