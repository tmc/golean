package synthesis

import (
	"context"
	"crypto/sha256"
	_ "embed"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"time"

	"github.com/tmc/golean/exp/internal/batchinspect"
	"github.com/tmc/golean/internal/leanprobe"
	"github.com/tmc/golean/internal/leanquery"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
	"github.com/tmc/golean/worker"
)

//go:embed encode.lean
var encoder string

//go:embed corpus.lean
var script string

// Provenance identifies the inputs for an entire export or check.
type Provenance struct {
	Toolchain toolchain.Identity `json:"toolchain"`
	Script    string             `json:"scriptSHA256"`
	Sources   string             `json:"sourcesSHA256"`
	Build     string             `json:"buildSHA256"`
}

// Options selects the modules and contents of an export. By default, export
// all locally built modules with available bodies, excluding internal names.
type Options struct {
	Modules   []string `json:"modules"`
	TypesOnly bool     `json:"typesOnly"`
	Internal  bool     `json:"internal"`
}

// Record is one JSON Lines corpus entry. ID identifies the named declaration
// across module moves. StatementID and BodyID identify its expressions.
type Record struct {
	Schema      string      `json:"schema"`
	Provenance  Provenance  `json:"provenance"`
	Module      string      `json:"module"`
	Name        string      `json:"name"`
	Path        []Component `json:"path"`
	Kind        string      `json:"kind"`
	Universes   []string    `json:"universes"`
	Statement   Expr        `json:"statement"`
	Body        Expr        `json:"body,omitempty"`
	BodyStatus  string      `json:"bodyStatus"`
	ID          string      `json:"id"`
	StatementID string      `json:"statementID"`
	BodyID      string      `json:"bodyID,omitempty"`
}

// Candidate uses the same positional universes as an exported record.
// A nil proof asks only whether Statement is a well-formed proposition.
type Candidate struct {
	Parameters int  `json:"parameters"`
	Statement  Expr `json:"statement"`
	Proof      Expr `json:"proof"`
}

// Result distinguishes proposition formation from kernel acceptance of a
// supplied proof. Inspect Axioms before relying on a proof.
type Result struct {
	Status string   `json:"status"`
	Axioms []string `json:"axioms"`
}

type request struct {
	Match    *Proposition `json:"match,omitempty"`
	Modules  []string     `json:"modules"`
	Bodies   bool         `json:"bodies"`
	Internal bool         `json:"internal"`
}

// run spools one line per declaration to a private file, so a large corpus
// is never held in memory. Only completed, stable runs reach consume.
func run(ctx context.Context, dir string, req request, consume func(*json.Decoder, project, int) error) error {
	if _, ok := ctx.Deadline(); !ok {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, 30*time.Minute)
		defer cancel()
	}
	proj, err := prepare(ctx, dir, req.Modules)
	if err != nil {
		return err
	}
	req.Modules = proj.modules
	input, err := json.Marshal(req)
	if err != nil {
		return err
	}
	tmp, err := os.MkdirTemp("", "golean-synthesis-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(tmp)

	main := filepath.Join(tmp, "Corpus.lean")
	path := filepath.Join(tmp, "rows.jsonl")
	program := source
	if req.Match != nil {
		program = []byte(leanquery.Prelude + encoder + matcher)
		proj.provenance.Script = fmt.Sprintf("%x", sha256.Sum256(program))
	}
	if err := leanprobe.Require(ctx, proj.tc, "synthesis", program); err != nil {
		return err
	}
	if err := os.WriteFile(main, program, 0600); err != nil {
		return err
	}
	cmd := lake.Command(ctx, proj.tc, proj.root, "env", "lean", "--run", main, path)
	cmd.Env = append(cmd.Env, "LEAN_ABORT_ON_PANIC=1")
	res, err := worker.RunCaptured(ctx, cmd, append(input, '\n'), 64<<10, 64<<10, true)
	if err != nil {
		return fmt.Errorf("Lean synthesis: %w: %s%s", err, res.Stderr, res.Stdout)
	}
	count, err := strconv.Atoi(strings.TrimSpace(string(res.Stdout)))
	if err != nil || count < 0 {
		return fmt.Errorf("invalid worker count %q", res.Stdout)
	}
	if err := proj.fresh(ctx); err != nil {
		return err
	}
	f, err := os.Open(path)
	if err != nil {
		return err
	}
	defer f.Close()
	dec := json.NewDecoder(f)
	dec.DisallowUnknownFields()
	if err := consume(dec, proj, count); err != nil {
		return err
	}
	if dec.Decode(new(any)) != io.EOF {
		return fmt.Errorf("unexpected trailing worker output")
	}
	return ctx.Err()
}

// Export writes one Record per line. Discard the output if Export fails.
func Export(ctx context.Context, dir string, opts Options, w io.Writer) error {
	req := request{Modules: opts.Modules, Internal: opts.Internal, Bodies: !opts.TypesOnly}
	return run(ctx, dir, req, func(d *json.Decoder, p project, count int) error {
		if count == 0 {
			return fmt.Errorf("no declarations exported")
		}
		enc := json.NewEncoder(w)
		for i := 0; i < count; i++ {
			if err := ctx.Err(); err != nil {
				return err
			}
			var r Record
			if err := d.Decode(&r); err != nil {
				return fmt.Errorf("record %d: %w", i, err)
			}
			if r.Module == "" || r.Name == "" || r.Kind == "" || !validName(r.Path) || r.Universes == nil {
				return fmt.Errorf("incomplete record %d", i)
			}
			r.Schema = "golean.synthesis/v1"
			r.Provenance = p.provenance
			r.ID = digest("decl", r.Path, r.Kind)
			var err error
			r.StatementID, err = r.Statement.ID(len(r.Universes))
			if err != nil {
				return fmt.Errorf("%s statement: %w", r.Name, err)
			}
			switch {
			case opts.TypesOnly && r.BodyStatus == "omitted" && r.Body == nil:
			case !opts.TypesOnly && r.BodyStatus == "unavailable" && r.Body == nil:
			case !opts.TypesOnly && r.BodyStatus == "present":
				r.BodyID, err = r.Body.ID(len(r.Universes))
				if err != nil {
					return fmt.Errorf("%s body: %w", r.Name, err)
				}
			default:
				return fmt.Errorf("%s: inconsistent body evidence", r.Name)
			}
			if err := enc.Encode(r); err != nil {
				return err
			}
		}
		return nil
	})
}

var source = []byte(leanquery.Prelude + encoder + script)

type project struct {
	root       string
	tc         toolchain.Toolchain
	modules    []string
	provenance Provenance
}

func prepare(ctx context.Context, dir string, modules []string) (project, error) {
	root, err := toolchain.Find(dir)
	if err != nil {
		return project{}, err
	}
	tc, err := toolchain.Subprocess(ctx, root)
	if err != nil {
		return project{}, err
	}
	if err := lake.Check(ctx, tc, root); err != nil {
		return project{}, err
	}
	mods, b, s, err := batchinspect.Snapshot(ctx, root, modules)
	if err != nil {
		return project{}, err
	}

	p := Provenance{Toolchain: tc.Identity(), Script: fmt.Sprintf("%x", sha256.Sum256(source)), Build: b, Sources: s}
	return project{root, tc, mods, p}, nil
}

func (p project) fresh(ctx context.Context) error {
	_, b, s, err := batchinspect.Snapshot(ctx, p.root, p.modules)
	if err != nil {
		return err
	}
	if b != p.provenance.Build || s != p.provenance.Sources {
		return batchinspect.ErrInputsChanged
	}
	return ctx.Err()
}
