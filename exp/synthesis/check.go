package synthesis

import (
	"bufio"
	"bytes"
	"context"
	"crypto/rand"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"sync"
	"time"

	"github.com/tmc/golean/internal/leanprobe"
	"github.com/tmc/golean/lake"
)

// Checker holds one read-only environment across batches. Checks serialize.
// Call Close to release the worker. A failed exchange invalidates the checker.
type Checker struct {
	mu     sync.Mutex
	p      project
	dir    string
	cmd    *exec.Cmd
	cancel context.CancelFunc
	in     io.WriteCloser
	out    io.ReadCloser
}

// Open imports modules once. The context controls the worker lifetime.
func Open(ctx context.Context, dir string, modules []string) (*Checker, error) {
	if len(modules) == 0 {
		return nil, fmt.Errorf("expected at least one module")
	}
	p, err := prepare(ctx, dir, modules)
	if err != nil {
		return nil, err
	}
	tmp, err := os.MkdirTemp("", "golean-check-")
	if err != nil {
		return nil, err
	}
	ctx, cancel := context.WithCancel(ctx)
	c := &Checker{p: p, dir: tmp, cancel: cancel}
	if err := c.start(ctx); err != nil {
		c.Close()
		return nil, err
	}
	return c, nil
}

func (c *Checker) start(ctx context.Context) error {
	if err := leanprobe.Require(ctx, c.p.tc, "synthesis", source); err != nil {
		return err
	}
	path := filepath.Join(c.dir, "Corpus.lean")
	if err := os.WriteFile(path, source, 0600); err != nil {
		return err
	}
	cmd := lake.Command(ctx, c.p.tc, c.p.root, "env", "lean", "--run", path, "--serve")
	cmd.Env = append(cmd.Env, "LEAN_ABORT_ON_PANIC=1")
	isolateProcessGroup(cmd)
	cmd.Cancel = func() error { killProcessGroup(cmd); return nil }
	cmd.WaitDelay = time.Second
	var err error
	c.in, err = cmd.StdinPipe()
	if err != nil {
		return err
	}
	c.out, err = cmd.StdoutPipe()
	if err != nil {
		return err
	}
	if err := cmd.Start(); err != nil {
		return err
	}
	c.cmd = cmd
	if err := json.NewEncoder(c.in).Encode(request{Modules: c.p.modules}); err != nil {
		return err
	}
	startup, cancel := context.WithTimeout(ctx, 3*time.Minute)
	defer cancel()
	if _, err := c.exchange(startup, []Candidate{}); err != nil {
		return fmt.Errorf("open Lean checker: %w", err)
	}
	return c.p.fresh(ctx)
}

// Close stops the checker and removes its private script.
func (c *Checker) Close() error {
	c.mu.Lock()
	defer c.mu.Unlock()
	return c.close()
}

func (c *Checker) close() error {
	if c.cancel == nil {
		return nil
	}
	c.cancel()
	c.cancel = nil
	if c.in != nil {
		c.in.Close()
	}
	if c.out != nil {
		c.out.Close()
	}
	if c.cmd != nil {
		_ = c.cmd.Wait()
	}
	return os.RemoveAll(c.dir)
}

// Check checks candidates in order. No candidate is installed into the
// environment of another. Invalid propositions and proofs are results.
// Malformed graphs, stale inputs or a failed worker return no results.
func (c *Checker) Check(ctx context.Context, cs []Candidate) ([]Result, Provenance, error) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.cancel == nil {
		return nil, Provenance{}, fmt.Errorf("closed checker")
	}
	if len(cs) == 0 {
		return nil, Provenance{}, fmt.Errorf("empty candidate batch")
	}
	if _, ok := ctx.Deadline(); !ok {
		var cancel context.CancelFunc
		ctx, cancel = context.WithTimeout(ctx, 3*time.Minute)
		defer cancel()
	}
	normalized := slices.Clone(cs)
	for i, v := range cs {
		if _, err := v.Statement.ID(v.Parameters); err != nil {
			return nil, Provenance{}, fmt.Errorf("candidate %d: %w", i, err)
		}
		if v.Proof == nil {
			normalized[i].Proof = Expr{}
		} else if _, err := v.Proof.ID(v.Parameters); err != nil {
			return nil, Provenance{}, fmt.Errorf("candidate %d proof: %w", i, err)
		}
	}
	if err := c.p.fresh(ctx); err != nil {
		c.close()
		return nil, Provenance{}, err
	}
	rs, err := c.exchange(ctx, normalized)
	if err == nil {
		err = c.p.fresh(ctx)
	}
	if err != nil {
		c.close()
		return nil, Provenance{}, err
	}
	return rs, c.p.provenance, nil
}

func (c *Checker) exchange(ctx context.Context, cs []Candidate) ([]Result, error) {
	nonce := rand.Text()
	stop := context.AfterFunc(ctx, c.cancel)
	defer stop()
	if err := json.NewEncoder(c.in).Encode(struct {
		Nonce      string      `json:"nonce"`
		Candidates []Candidate `json:"candidates"`
	}{nonce, cs}); err != nil {
		return nil, err
	}
	line, err := bufio.NewReader(io.LimitReader(c.out, 64<<20)).ReadBytes('\n')
	if ctx.Err() != nil {
		return nil, ctx.Err()
	}
	if err != nil {
		return nil, fmt.Errorf("read Lean response: %w", err)
	}
	payload, ok := bytes.CutPrefix(line, []byte(nonce+" "))
	if !ok {
		return nil, fmt.Errorf("unexpected Lean response")
	}
	var rs []Result
	if err := json.Unmarshal(payload, &rs); err != nil {
		return nil, err
	}
	if len(rs) != len(cs) {
		return nil, fmt.Errorf("expected %d results, got %d", len(cs), len(rs))
	}
	for i, r := range rs {
		switch r.Status {
		case "proved", "invalid_proof":
			if len(cs[i].Proof) == 0 {
				return nil, fmt.Errorf("unexpected proof result %d", i)
			}
		case "proposition":
			if len(cs[i].Proof) != 0 {
				return nil, fmt.Errorf("unchecked proof %d", i)
			}
		case "ill_typed", "not_proposition", "sorry":
		default:
			return nil, fmt.Errorf("unexpected status %q", r.Status)
		}
		if r.Axioms == nil || slices.Contains(r.Axioms, "sorryAx") != (r.Status == "sorry") {
			return nil, fmt.Errorf("inconsistent axioms for result %d", i)
		}
	}
	return rs, nil
}

// Check opens a checker for one batch. Use Open for adaptive searches.
func Check(ctx context.Context, dir string, modules []string, cs []Candidate) ([]Result, Provenance, error) {
	c, err := Open(ctx, dir, modules)
	if err != nil {
		return nil, Provenance{}, err
	}
	defer c.Close()
	return c.Check(ctx, cs)
}
