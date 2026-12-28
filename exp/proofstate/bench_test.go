package proofstate_test

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"testing"
	"time"

	"github.com/tmc/golean/editor"
	"github.com/tmc/golean/exp/proofstate"
	"github.com/tmc/golean/exp/synthesis"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

func openBenchToolchain(b *testing.B, root string) (toolchain.Toolchain, error) {
	b.Helper()
	ctx := b.Context()
	tc, err := toolchain.Subprocess(ctx, root)
	if err != nil {
		return toolchain.Toolchain{}, err
	}
	if _, err := lake.Build(ctx, tc, root, lake.BuildOptions{}, "Bench"); err != nil {
		return toolchain.Toolchain{}, err
	}
	return tc, nil
}

type latencyStats struct {
	count int
	min   time.Duration
	p50   time.Duration
	p95   time.Duration
	max   time.Duration
	mean  time.Duration
}

func computeStats(samples []time.Duration) latencyStats {
	cp := slices.Clone(samples)
	slices.Sort(cp)
	var sum time.Duration
	for _, d := range cp {
		sum += d
	}
	n := len(cp)
	p := func(pct float64) time.Duration {
		idx := int(float64(n-1) * pct)
		return cp[idx]
	}
	return latencyStats{
		count: n,
		min:   cp[0],
		p50:   p(0.50),
		p95:   p(0.95),
		max:   cp[n-1],
		mean:  sum / time.Duration(n),
	}
}

func (s latencyStats) String() string {
	return fmt.Sprintf("n=%d min=%s p50=%s p95=%s max=%s mean=%s",
		s.count, s.min.Round(time.Microsecond), s.p50.Round(time.Microsecond),
		s.p95.Round(time.Microsecond), s.max.Round(time.Microsecond), s.mean.Round(time.Microsecond))
}

// TestLatencyComparison measures cold startup and warm latency (including p50
// and p95) comparing editor.Session, exp/proofstate (lean --run and cached
// binary, single Try and 10-tactic TryMany), and exp/synthesis.Checker.
// Run with: GOLEAN_BENCH_PROOFSTATE=1 GOWORK=off go test -v -count=1 -run TestLatencyComparison ./exp/proofstate
func TestLatencyComparison(t *testing.T) {
	if os.Getenv("GOLEAN_BENCH_PROOFSTATE") != "1" {
		t.Skip("set GOLEAN_BENCH_PROOFSTATE=1 to run latency comparison")
	}
	ctx := t.Context()
	root, tc := buildFixtureProject(t, "v4.37.1")

	const stmt = "∀ (a b : Nat), a + b = b + a ∧ a + 0 = a"
	tactics := []string{
		"skip",
		"intro a b",
		"intro a b; constructor",
		"intro a b; exact ⟨Nat.add_comm a b, Nat.add_zero a⟩",
		"intro a b; omega",
		"intro a b; constructor\n· omega\n· rfl",
		"exact Nat.zero",
		"nonexistent_tactic_xyz",
		"sorry",
		"intro a b; let c := a + b; constructor",
	}

	// 1. editor.Session (lean --server LSP): cold open + warm single-tactic edits.
	const coldRuns = 3
	probeFile := filepath.Join(root, "Probe.lean")
	var editorCold []time.Duration
	for i := 0; i < coldRuns; i++ {
		t0 := time.Now()
		es, err := editor.Open(ctx, probeFile)
		if err != nil {
			t.Fatalf("editor.Open: %v", err)
		}
		_, err = es.Check(ctx, 1, "import Demo\ntheorem p : "+stmt+" := by\n  skip\n", &editor.Position{Line: 2, Character: 2})
		if err != nil {
			es.Close()
			t.Fatalf("editor.Check cold: %v", err)
		}
		editorCold = append(editorCold, time.Since(t0))
		es.Close()
	}

	es, err := editor.Open(ctx, probeFile)
	if err != nil {
		t.Fatalf("editor.Open warm: %v", err)
	}
	defer es.Close()
	// Warmup edit
	if _, err := es.Check(ctx, 1, "import Demo\ntheorem p : "+stmt+" := by\n  skip\n", &editor.Position{Line: 2, Character: 2}); err != nil {
		t.Fatalf("editor warmup: %v", err)
	}
	var editorWarm []time.Duration
	ver := 2
	for round := 0; round < 2; round++ {
		for _, tac := range tactics {
			text := "import Demo\ntheorem p : " + stmt + " := by\n  " + tac + "\n"
			t0 := time.Now()
			if _, err := es.Check(ctx, ver, text, &editor.Position{Line: 2, Character: 2}); err != nil {
				t.Fatalf("editor.Check v%d: %v", ver, err)
			}
			editorWarm = append(editorWarm, time.Since(t0))
			ver++
		}
	}

	// 2a. exp/proofstate (UseCache: false, lean --run): cold Open.
	var psRunCold []time.Duration
	for i := 0; i < coldRuns; i++ {
		t0 := time.Now()
		s, err := proofstate.Open(ctx, root, proofstate.OpenOptions{
			Modules:   []string{"Demo"},
			UseCache:  false,
			Toolchain: &tc,
		})
		if err != nil {
			t.Fatalf("proofstate.Open(run): %v", err)
		}
		psRunCold = append(psRunCold, time.Since(t0))
		s.Close()
	}

	// 2b. exp/proofstate (UseCache: true, compiled binary): warm cache once, then measure cold Open.
	warmupPS, err := proofstate.Open(ctx, root, proofstate.OpenOptions{
		Modules:   []string{"Demo"},
		UseCache:  true,
		Toolchain: &tc,
	})
	if err != nil {
		t.Fatalf("proofstate.Open(cache warmup): %v", err)
	}
	warmupPS.Close()

	var psCacheCold []time.Duration
	for i := 0; i < coldRuns; i++ {
		t0 := time.Now()
		s, err := proofstate.Open(ctx, root, proofstate.OpenOptions{
			Modules:   []string{"Demo"},
			UseCache:  true,
			Toolchain: &tc,
		})
		if err != nil {
			t.Fatalf("proofstate.Open(cache): %v", err)
		}
		psCacheCold = append(psCacheCold, time.Since(t0))
		s.Close()
	}

	// Warm exp/proofstate measurements (single Try and 10-tactic TryMany).
	ps, err := proofstate.Open(ctx, root, proofstate.OpenOptions{
		Modules:   []string{"Demo"},
		UseCache:  true,
		Toolchain: &tc,
	})
	if err != nil {
		t.Fatalf("proofstate.Open(warm): %v", err)
	}
	defer ps.Close()
	st, err := ps.StartGoal(ctx, stmt)
	if err != nil {
		t.Fatalf("StartGoal: %v", err)
	}
	var psWarmTry []time.Duration
	var winningID proofstate.StateID
	for round := 0; round < 3; round++ {
		for idx, tac := range tactics {
			t0 := time.Now()
			res, err := ps.Try(ctx, st.ID, tac, proofstate.Budget{})
			if err != nil {
				t.Fatalf("Try(%q): %v", tac, err)
			}
			psWarmTry = append(psWarmTry, time.Since(t0))
			if res.State != nil {
				if idx == 3 && winningID == "" {
					winningID = res.State.ID
				} else {
					_ = ps.Release(ctx, res.State.ID)
				}
			}
		}
	}

	var psWarmBatch10 []time.Duration
	var psWarmBatchPerTactic []time.Duration
	for round := 0; round < 10; round++ {
		t0 := time.Now()
		rs, err := ps.TryMany(ctx, st.ID, tactics, proofstate.Budget{})
		if err != nil {
			t.Fatalf("TryMany: %v", err)
		}
		d := time.Since(t0)
		psWarmBatch10 = append(psWarmBatch10, d)
		psWarmBatchPerTactic = append(psWarmBatchPerTactic, d/time.Duration(len(tactics)))
		var relIDs []proofstate.StateID
		for _, r := range rs {
			if r.State != nil {
				relIDs = append(relIDs, r.State.ID)
			}
		}
		_ = ps.Release(ctx, relIDs...)
	}

	// Extract proof candidate for exp/synthesis comparison.
	cand, err := ps.Extract(ctx, winningID)
	if err != nil {
		t.Fatalf("Extract: %v", err)
	}

	// 3. exp/synthesis.Checker: cold Open + warm single Check.
	var synthCold []time.Duration
	for i := 0; i < coldRuns; i++ {
		t0 := time.Now()
		c, err := synthesis.Open(ctx, root, []string{"Demo"})
		if err != nil {
			t.Fatalf("synthesis.Open: %v", err)
		}
		synthCold = append(synthCold, time.Since(t0))
		c.Close()
	}

	checker, err := synthesis.Open(ctx, root, []string{"Demo"})
	if err != nil {
		t.Fatalf("synthesis.Open warm: %v", err)
	}
	defer checker.Close()
	var synthWarm []time.Duration
	for i := 0; i < 30; i++ {
		t0 := time.Now()
		rs, _, err := checker.Check(ctx, []synthesis.Candidate{cand})
		if err != nil || len(rs) != 1 || rs[0].Status != "proved" {
			t.Fatalf("synthesis.Check: err=%v rs=%+v", err, rs)
		}
		synthWarm = append(synthWarm, time.Since(t0))
	}

	t.Logf("=== Lean v4.37.1 Latency Comparison (fresh measurements) ===")
	t.Logf("editor.Session cold (open+1st check):   %s", computeStats(editorCold))
	t.Logf("editor.Session warm (per tactic):       %s", computeStats(editorWarm))
	t.Logf("proofstate cold (lean --run):           %s", computeStats(psRunCold))
	t.Logf("proofstate cold (cached binary):        %s", computeStats(psCacheCold))
	t.Logf("proofstate warm Try (per tactic):       %s", computeStats(psWarmTry))
	t.Logf("proofstate warm TryMany (10 tactics):   %s", computeStats(psWarmBatch10))
	t.Logf("proofstate warm TryMany (per tactic):   %s", computeStats(psWarmBatchPerTactic))
	t.Logf("synthesis.Checker cold (Open):          %s", computeStats(synthCold))
	t.Logf("synthesis.Checker warm (Check 1 cand):  %s", computeStats(synthWarm))
}

func BenchmarkTry(b *testing.B) {
	ctx := b.Context()
	root := b.TempDir()
	files := map[string]string{
		"lean-toolchain": "leanprover/lean4:v4.37.1\n",
		"lakefile.toml":  "name = \"bench\"\n[[lean_lib]]\nname = \"Bench\"\n",
		"Bench.lean":     "def benchOk : Nat := 1\n",
	}
	for name, content := range files {
		if err := os.WriteFile(filepath.Join(root, name), []byte(content), 0600); err != nil {
			b.Fatal(err)
		}
	}
	tc, err := openBenchToolchain(b, root)
	if err != nil {
		b.Skip(err)
	}
	sess, err := proofstate.Open(ctx, root, proofstate.OpenOptions{
		Modules:   []string{"Bench"},
		UseCache:  true,
		Toolchain: &tc,
	})
	if err != nil {
		b.Fatal(err)
	}
	defer sess.Close()
	st, err := sess.StartGoal(ctx, "∀ (a b : Nat), a + b = b + a")
	if err != nil {
		b.Fatal(err)
	}
	b.ResetTimer()
	for i := 0; i < b.N; i++ {
		res, err := sess.Try(ctx, st.ID, "intro a b; exact Nat.add_comm a b", proofstate.Budget{})
		if err != nil || !res.OK {
			b.Fatalf("Try: err=%v res=%+v", err, res)
		}
		if res.State != nil {
			_ = sess.Release(ctx, res.State.ID)
		}
	}
}
