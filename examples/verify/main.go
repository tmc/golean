// Command verify demonstrates v0.3 Lean proposition elaboration, proof
// checking, isolated environment declaration reuse, and negative controls
// using package proof.
package main

import (
	"context"
	"errors"
	"fmt"
	"log"
	"os"
	"path/filepath"
	"time"

	"github.com/tmc/golean/expr"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/proof"
	"github.com/tmc/golean/toolchain"
)

func main() {
	if err := run(); err != nil {
		log.Fatal(err)
	}
}

func run() error {
	ctx, cancel := context.WithTimeout(context.Background(), 3*time.Minute)
	defer cancel()

	dir, cleanup, err := prepareProject(ctx)
	if err != nil {
		return err
	}
	defer cleanup()

	sess, err := proof.Open(ctx, dir, proof.OpenOptions{
		Modules:  []string{"Demo"},
		UseCache: true,
	})
	if err != nil {
		return fmt.Errorf("open proof session: %w", err)
	}
	defer sess.Close()

	root := sess.Root()
	propSrc := "∀ n : Nat, n + 0 = n"
	prop, err := root.Elaborate(ctx, propSrc)
	if err != nil {
		return fmt.Errorf("elaborate %q: %w", propSrc, err)
	}

	res, err := root.CheckProof(ctx, prop, "simp", proof.CoreAxiomPolicy())
	if err != nil {
		return fmt.Errorf("check proof: %w", err)
	}
	fmt.Printf("proved=%t statementID=%s bodyID=%s axioms=%v deps=%d diags=%d toolchain=%s build=%s\n",
		res.Proved, res.StatementID[:16], res.BodyID[:16], res.Axioms,
		len(res.Dependencies), len(res.Diagnostics), res.Provenance.Toolchain.Release, res.Provenance.BuildSHA256[:16])

	// Define Demo.add_zero_client on an isolated branch and reuse it in a
	// second theorem on that branch without mutating root or any sibling branch.
	sibling, err := root.Fork(ctx)
	if err != nil {
		return fmt.Errorf("fork sibling: %w", err)
	}
	defer sibling.Release(ctx)

	thmName := expr.StrName("Demo", "add_zero_client")
	branch, info, err := root.DefineTheorem(ctx, thmName, propSrc, "simp", proof.CoreAxiomPolicy())
	if err != nil {
		return fmt.Errorf("define theorem: %w", err)
	}
	fmt.Printf("defined %s in isolated branch (axioms=%v)\n", info.Name, info.Axioms)

	thm2Name := expr.StrName("Demo", "add_zero_twice")
	branch2, info2, err := branch.DefineTheorem(
		ctx,
		thm2Name,
		"∀ n : Nat, (n + 0) + 0 = n",
		"intro n; exact Eq.trans (Demo.add_zero_client (n + 0)) (Demo.add_zero_client n)",
		proof.CoreAxiomPolicy(),
	)
	if err != nil {
		return fmt.Errorf("reuse theorem on isolated branch: %w", err)
	}
	defer branch2.Release(ctx)
	fmt.Printf("reused %s -> defined %s (deps=%v)\n", thmName, info2.Name, info2.Dependencies)

	// Negative control 1: wrong hypothesis / proof rejected.
	if _, err := root.CheckProof(ctx, prop, "exact Nat.zero", proof.CoreAxiomPolicy()); !errors.Is(err, proof.ErrRejected) {
		return fmt.Errorf("expected ErrRejected on wrong proof, got %v", err)
	}
	// Negative control 2: sorry rejected unconditionally.
	if _, err := root.CheckProof(ctx, prop, "sorry", proof.AxiomPolicy{AllowCore: true, AllowCustom: []string{"sorryAx"}}); !errors.Is(err, proof.ErrHasSorry) {
		return fmt.Errorf("expected ErrHasSorry on sorry, got %v", err)
	}
	// Negative control 3: parent and sibling do not see branch declaration.
	if _, err := root.Lookup(ctx, thmName); !errors.Is(err, proof.ErrRejected) {
		return fmt.Errorf("declaration leaked into root: %v", err)
	}
	if _, err := sibling.Lookup(ctx, thmName); !errors.Is(err, proof.ErrRejected) {
		return fmt.Errorf("declaration leaked into sibling: %v", err)
	}
	// Negative control 4: released branch handle rejected with ErrStaleHandle.
	if err := branch.Release(ctx); err != nil {
		return fmt.Errorf("release branch: %w", err)
	}
	if _, err := branch.Lookup(ctx, thmName); !errors.Is(err, proof.ErrStaleHandle) {
		return fmt.Errorf("expected ErrStaleHandle on released branch, got %v", err)
	}
	fmt.Println("all negative controls passed")
	return nil
}

func prepareProject(ctx context.Context) (string, func(), error) {
	if len(os.Args) > 1 {
		return os.Args[1], func() {}, nil
	}
	dir, err := os.MkdirTemp("", "golean-verify-")
	if err != nil {
		return "", nil, err
	}
	cleanup := func() { _ = os.RemoveAll(dir) }
	files := map[string]string{
		"lean-toolchain": "leanprover/lean4:v4.37.1\n",
		"lakefile.toml":  "name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\n",
		"Demo.lean":      "def demoVersion : Nat := 1\n",
	}
	for name, body := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0600); err != nil {
			cleanup()
			return "", nil, err
		}
	}
	tc, err := toolchain.Subprocess(ctx, dir)
	if err != nil {
		cleanup()
		return "", nil, err
	}
	if _, err := lake.Build(ctx, tc, dir, lake.BuildOptions{}, "Demo"); err != nil {
		cleanup()
		return "", nil, err
	}
	return dir, cleanup, nil
}
