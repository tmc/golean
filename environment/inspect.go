package environment

import (
	"context"
	"crypto/rand"
	"crypto/sha256"
	"fmt"
	"os"
	"path/filepath"
	"time"

	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
	"github.com/tmc/golean/worker"
)

// QueryHash returns the SHA-256 digest of the embedded Lean inspection script.
func QueryHash() [32]byte {
	return sha256.Sum256(source)
}

// Inspection is a rich audit record for one declaration, combining its kernel
// type expression, canonical statement hashes, transitive axioms, transitive
// constant dependencies, and unsafe/extern/implementedBy dependency flags.
type Inspection struct {
	// DependencyModules gives the defining module of each external or replaced dependency.
	DependencyModules map[string]string `json:"dependencyModules,omitempty"`
	// TrueConclusion and FalseHypothesis use Lean weak-head reduction under binders.
	TrueConclusion  bool `json:"trueConclusion,omitempty"`
	FalseHypothesis bool `json:"falseHypothesis,omitempty"`
	// CheckedConclusion recognizes a conclusion headed by a constant named Checked.
	CheckedConclusion  bool       `json:"checkedConclusion,omitempty"`
	Provenance         Provenance `json:"provenance"`
	Name               string     `json:"name"`
	Module             string     `json:"module"`
	Kind               string     `json:"kind"`
	Type               string     `json:"type"`
	NormalizedType     string     `json:"normalizedType,omitempty"`
	Universes          []string   `json:"universes"`
	TypeExpr           []Node     `json:"typeExpr,omitempty"`
	CanonicalTypeHash  string     `json:"canonicalTypeHash,omitempty"`
	ExactTypeHash      string     `json:"exactTypeHash,omitempty"`
	Axioms             []string   `json:"axioms"`
	TypeUses           []string   `json:"typeUses"`
	BodyUses           []string   `json:"bodyUses"`
	TransitiveDeps     []string   `json:"transitiveDeps"`
	TypeTransitiveDeps []string   `json:"typeTransitiveDeps"`
	Unsafe             bool       `json:"unsafe"`
	Extern             bool       `json:"extern"`
	ImplementedBy      *string    `json:"implementedBy"`
	UnsafeDeps         []string   `json:"unsafeDeps"`
	ExternDeps         []string   `json:"externDeps"`
	ImplementedByDeps  []string   `json:"implementedByDeps"`
}

// Inspect imports module once and returns full [Inspection] records for names.
// When names is empty, Inspect returns records for all non-internal
// declarations defined in module, sorted by name.
func Inspect(ctx context.Context, dir, module string, names ...string) ([]Inspection, error) {
	root, err := toolchain.Find(dir)
	if err != nil {
		return nil, err
	}
	tc, err := toolchain.Subprocess(ctx, root)
	if err != nil {
		return nil, err
	}
	if err := lake.Check(ctx, tc, root); err != nil {
		return nil, err
	}
	return InspectWithToolchain(ctx, tc, root, module, names...)
}

// InspectWithToolchain is like [Inspect] but reuses an already verified
// [toolchain.Toolchain] for root, avoiding repeated toolchain discovery checks.
func InspectWithToolchain(ctx context.Context, tc toolchain.Toolchain, root, module string, names ...string) ([]Inspection, error) {
	for _, name := range names {
		if name == "" {
			return nil, fmt.Errorf("empty declaration name")
		}
	}
	var rows []Inspection
	if err := queryWithToolchain(ctx, tc, root, module, &rows, "inspect", names...); err != nil {
		return nil, err
	}
	if err := finalizeInspections(rows, names); err != nil {
		return nil, err
	}
	return rows, nil
}

func queryWithToolchain(ctx context.Context, tc toolchain.Toolchain, root, module string, v any, mode string, names ...string) error {
	if _, ok := ctx.Deadline(); !ok {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, 3*time.Minute)
		defer cancel()
	}
	before, err := buildDigest(ctx, root)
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
	args := []string{"env", "lean", "--run", path, module, mode}
	cmd := lake.Command(ctx, tc, root, append(args, names...)...)
	nonce := rand.Text()
	res, err := worker.RunCaptured(ctx, cmd, []byte(nonce+"\n"), 64<<20, 64<<10, false)
	if err != nil {
		if len(res.Stdout) > 0 {
			return fmt.Errorf("query %s: %w: %s", module, err, res.Stdout)
		}
		return fmt.Errorf("query %s: %w", module, err)
	}
	if err := decode(res.Stdout, nonce, v); err != nil {
		return err
	}
	return finishQuery(ctx, tc, root, module, before, v)
}

func finalizeInspections(rows []Inspection, requested []string) error {
	if len(requested) > 0 && len(rows) != len(requested) {
		return fmt.Errorf("got %d inspections for %d declarations", len(rows), len(requested))
	}
	for i := range rows {
		r := &rows[i]
		if len(requested) > 0 && r.Name != requested[i] {
			return fmt.Errorf("unexpected inspection name %q, want %q", r.Name, requested[i])
		}
		if r.Name == "" || r.Module == "" || r.Kind == "" || r.Type == "" || r.Axioms == nil {
			return fmt.Errorf("incomplete inspection for %q", r.Name)
		}
		r.NormalizedType = NormalizeType(r.Type)
		if len(r.TypeExpr) > 0 {
			canon, err := CanonicalTypeHash(r.Universes, r.TypeExpr)
			if err != nil {
				return fmt.Errorf("canonical type hash for %s: %w", r.Name, err)
			}
			exact, err := ExactTypeHash(r.Universes, r.TypeExpr)
			if err != nil {
				return fmt.Errorf("exact type hash for %s: %w", r.Name, err)
			}
			r.CanonicalTypeHash = canon
			r.ExactTypeHash = exact
		}
	}
	return nil
}
