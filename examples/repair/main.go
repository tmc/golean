// Command repair demonstrates v0.5 end-to-end interactive proof repair:
// retrieving policy-compliant lemmas, exploring candidate tactics on a forked
// state, extracting the closed theorem term, and running fresh independent
// kernel replay under CoreAxiomPolicy.
package main

import (
	"context"
	"fmt"
	"log"
	"os"
	"path/filepath"
	"time"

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
		Modules:  []string{"Repair"},
		UseCache: true,
	})
	if err != nil {
		return fmt.Errorf("open proof session: %w", err)
	}
	defer sess.Close()

	env := sess.Root()

	// Retrieve policy-compliant candidate lemmas while excluding the broken target.
	hits, err := env.FindLemmas(ctx, proof.LemmaQuery{
		GoalTarget:   "∀ (a b : Nat), a + b = b + a",
		HeadConst:    "addCommHelper",
		ExcludeNames: []string{"brokenTarget"},
		Limit:        5,
	})
	if err != nil {
		return fmt.Errorf("find lemmas: %w", err)
	}
	if len(hits) == 0 {
		return fmt.Errorf("no candidate lemmas found")
	}
	fmt.Printf("retrieved %d policy-verified lemma(s): top=%s axioms=%v\n", len(hits), hits[0].Name, hits[0].Axioms)

	st, err := env.StartGoal(ctx, "∀ (a b : Nat), a + b = b + a")
	if err != nil {
		return fmt.Errorf("start goal: %w", err)
	}
	forkID, err := sess.ForkState(ctx, st.ID)
	if err != nil {
		return fmt.Errorf("fork state: %w", err)
	}

	candidates := []string{"exact Nat.zero"} // failing repair candidate
	for _, h := range hits {
		candidates = append(candidates, fmt.Sprintf("intro a b; exact %s a b", h.Name))
	}
	results, err := sess.TryMany(ctx, forkID, candidates, proof.Budget{})
	if err != nil {
		return fmt.Errorf("try repair candidates: %w", err)
	}

	var winID proof.StateID
	var winTactic string
	for _, r := range results {
		if r.OK && r.State != nil && r.State.Complete && !r.State.HasSorry {
			winID = r.State.ID
			winTactic = r.Tactic
			break
		}
	}
	if winID == "" {
		return fmt.Errorf("no candidate repaired goal")
	}

	decl, script, err := sess.Extract(ctx, winID)
	if err != nil {
		return fmt.Errorf("extract proof: %w", err)
	}
	ev, err := sess.VerifyReplay(ctx, winID, proof.CoreAxiomPolicy())
	if err != nil {
		return fmt.Errorf("independent replay failed: %w", err)
	}
	fmt.Printf("repaired with %q script=%v verified=%t freshProcess=%t kernelChecked=%t axioms=%v stmtID=%s\n",
		winTactic, script, ev.Verified, ev.FreshProcessOK, ev.KernelChecked, ev.Axioms, ev.StatementID[:16])
	_ = decl
	return nil
}

func prepareProject(ctx context.Context) (string, func(), error) {
	dir, err := os.MkdirTemp("", "golean-repair-")
	if err != nil {
		return "", nil, err
	}
	cleanup := func() { _ = os.RemoveAll(dir) }
	files := map[string]string{
		"lean-toolchain": "leanprover/lean4:v4.37.1\n",
		"lakefile.toml":  "name = \"repair\"\n[[lean_lib]]\nname = \"Repair\"\n",
		"Repair.lean": `axiom unsafeAxiom : ∀ (a b : Nat), a + b = b + a
theorem sorryHelper : ∀ (a b : Nat), a + b = b + a := by sorry
theorem addCommHelper (a b : Nat) : a + b = b + a := Nat.add_comm a b
theorem brokenTarget (a b : Nat) : a + b = b + a := by exact addCommHelper a b
`,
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
	if _, err := lake.Build(ctx, tc, dir, lake.BuildOptions{}, "Repair"); err != nil {
		cleanup()
		return "", nil, err
	}
	return dir, cleanup, nil
}
