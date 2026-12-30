package proof_test

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/proof"
	"github.com/tmc/golean/toolchain"
)

func TestLiveProofRepairWorkflow(t *testing.T) {
	if os.Getenv("GOLEAN_TEST_RELEASE") != "v4.37.1" {
		t.Skip("set GOLEAN_TEST_RELEASE=v4.37.1")
	}
	ctx := t.Context()
	rootDir := t.TempDir()
	files := map[string]string{
		"lean-toolchain": "leanprover/lean4:v4.37.1\n",
		"lakefile.toml":  "name = \"repairdemo\"\n[[lean_lib]]\nname = \"Repair\"\n",
		"Repair.lean": `axiom badAxiom : ∀ (a b : Nat), a + b = b + a
theorem sorryHelper : ∀ (a b : Nat), a + b = b + a := by sorry
theorem helperAddComm (a b : Nat) : a + b = b + a := Nat.add_comm a b
theorem targetGoal (a b : Nat) : a + b = b + a := helperAddComm a b
`,
	}
	for name, content := range files {
		if err := os.WriteFile(filepath.Join(rootDir, name), []byte(content), 0600); err != nil {
			t.Fatal(err)
		}
	}
	tc, err := toolchain.Subprocess(ctx, rootDir)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := lake.Build(ctx, tc, rootDir, lake.BuildOptions{}, "Repair"); err != nil {
		t.Fatal(err)
	}

	sess, err := proof.Open(ctx, rootDir, proof.OpenOptions{
		Modules:   []string{"Repair"},
		UseCache:  true,
		Toolchain: &tc,
	})
	if err != nil {
		t.Fatalf("Open: %v", err)
	}
	defer sess.Close()

	env := sess.Root()
	hits, err := env.FindLemmas(ctx, proof.LemmaQuery{
		GoalTarget:   "∀ (a b : Nat), a + b = b + a",
		HeadConst:    "helperAddComm",
		ExcludeNames: []string{"targetGoal"},
		Limit:        8,
	})
	if err != nil {
		t.Fatalf("FindLemmas: %v", err)
	}
	if len(hits) == 0 {
		t.Fatal("expected at least one lemma hit")
	}
	for _, h := range hits {
		if h.Name.String() == "targetGoal" || h.Name.String() == "sorryHelper" || h.Name.String() == "badAxiom" {
			t.Fatalf("unsafe or excluded lemma returned: %+v", h)
		}
	}

	st, err := env.StartGoal(ctx, "∀ (a b : Nat), a + b = b + a")
	if err != nil {
		t.Fatalf("StartGoal: %v", err)
	}
	forkID, err := sess.ForkState(ctx, st.ID)
	if err != nil {
		t.Fatalf("ForkState: %v", err)
	}

	var candidates []string
	candidates = append(candidates, "exact Nat.zero") // deliberate failing candidate
	for _, h := range hits {
		candidates = append(candidates, fmt.Sprintf("intro a b; exact %s a b", h.Name))
	}
	results, err := sess.TryMany(ctx, forkID, candidates, proof.Budget{})
	if err != nil {
		t.Fatalf("TryMany: %v", err)
	}

	var winID proof.StateID
	for _, r := range results {
		if r.OK && r.State != nil && r.State.Complete && !r.State.HasSorry {
			winID = r.State.ID
			break
		}
	}
	if winID == "" {
		t.Fatalf("no candidate repaired the broken proof: %+v", results)
	}

	decl, script, err := sess.Extract(ctx, winID)
	if err != nil {
		t.Fatalf("Extract: %v", err)
	}
	if decl == nil || len(script) == 0 {
		t.Fatalf("unexpected Extract: decl=%v script=%v", decl, script)
	}

	ev, err := sess.VerifyReplay(ctx, winID, proof.CoreAxiomPolicy())
	if err != nil {
		t.Fatalf("VerifyReplay: %v", err)
	}
	if !ev.Verified || !ev.FreshProcessOK || !ev.KernelChecked || slices.Contains(ev.Axioms, "sorryAx") {
		t.Fatalf("unexpected ReplayEvidence: %+v", ev)
	}
}
