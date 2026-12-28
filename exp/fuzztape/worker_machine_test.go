package fuzztape_test

import (
	"context"
	"errors"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	ft "github.com/tmc/fuzztape"
	ftcorpus "github.com/tmc/fuzztape/corpus"
	"github.com/tmc/golean/exp/challenge"
	expft "github.com/tmc/golean/exp/fuzztape"
	"github.com/tmc/golean/exp/proofstate"
)

func TestWorkerLifecycleModelMachine(t *testing.T) {
	m := expft.NewWorkerMachine(expft.WorkerConfig{
		Name:   "FuzzWorkerModel",
		MaxOps: 32,
		NewBackend: func(_ *ft.T) expft.WorkerBackend {
			return expft.NewModelBackend(expft.FaultConfig{})
		},
		VerifyFreshWorker: true,
	})
	m.Run(t, 200)
}

func TestWorkerLifecycleLiveLean4371(t *testing.T) {
	if os.Getenv("GOLEAN_TEST_RELEASE") != "v4.37.1" {
		t.Skip("set GOLEAN_TEST_RELEASE=v4.37.1")
	}

	ctx := t.Context()
	templateDir := t.TempDir()
	tc, err := expft.BuildLeanFixture(ctx, templateDir, "v4.37.1")
	if err != nil {
		t.Fatalf("Lean v4.37.1 fixture unavailable: %v", err)
	}

	t.Run("FullLifecycleAll12OpsAnd4Invariants", func(t *testing.T) {
		caseDir := t.TempDir()
		if err := expft.CopyDir(templateDir, caseDir); err != nil {
			t.Fatalf("CopyDir: %v", err)
		}
		lb := expft.NewLiveBackend(caseDir, tc, expft.FaultConfig{})
		defer lb.Close()

		// 1. open
		b1, err := lb.Open(ctx)
		if err != nil {
			t.Fatalf("open: %v", err)
		}
		if b1.Toolchain.Release != "v4.37.1" || b1.BuildSHA256 == "" || b1.SourcesSHA256 == "" {
			t.Fatalf("incomplete binding: %+v", b1)
		}

		// 2. check (StartGoal + Goals)
		const stmt = "∀ (a b : Nat), a + b = b + a ∧ a + 0 = a"
		root, err := lb.StartGoal(ctx, stmt)
		if err != nil || len(root.Goals) != 1 {
			t.Fatalf("StartGoal: err=%v st=%+v", err, root)
		}
		gotRoot, err := lb.Goals(ctx, root.ID)
		if err != nil || len(gotRoot.Goals) != 1 || gotRoot.Goals[0].MVarID != root.Goals[0].MVarID {
			t.Fatalf("Goals(root): err=%v st=%+v", err, gotRoot)
		}

		// 3. fork
		forkID, err := lb.Fork(ctx, root.ID)
		if err != nil || forkID == "" || forkID == root.ID {
			t.Fatalf("Fork: err=%v id=%q", err, forkID)
		}

		// 4. try (closing proof on fork; root must stay isolated)
		step, err := lb.Try(ctx, forkID, "intro a b; omega", proofstate.Budget{})
		if err != nil || !step.OK || step.State == nil || !step.State.Complete || step.State.HasSorry {
			t.Fatalf("Try closing tactic: err=%v res=%+v", err, step)
		}
		// Invariant 2: root untouched by sibling fork closing.
		rootAfterTry, err := lb.Goals(ctx, root.ID)
		if err != nil || rootAfterTry.Complete || len(rootAfterTry.Goals) != 1 || rootAfterTry.Goals[0].MVarID != root.Goals[0].MVarID {
			t.Fatalf("invariant 2 violated after Try on fork: err=%v st=%+v", err, rootAfterTry)
		}
		// Invariant 4: VerifyReplay + fresh independent worker match!
		ev1, err := lb.VerifyReplay(ctx, step.State.ID)
		if err != nil || !ev1.Verified || !ev1.FreshProcessOK || ev1.KernelStatus != "proved" {
			t.Fatalf("invariant 4 VerifyReplay failed: err=%v ev=%+v", err, ev1)
		}
		script, err := lb.Script(step.State.ID)
		if err != nil {
			t.Fatalf("Script: %v", err)
		}
		ev2, err := lb.VerifyIndependent(ctx, stmt, script)
		if err != nil || !ev2.Verified || !ev2.FreshProcessOK || ev2.StatementID != ev1.StatementID {
			t.Fatalf("invariant 4 VerifyIndependent mismatch: err=%v ev2=%+v want StatementID=%s", err, ev2, ev1.StatementID)
		}

		// 5. try_many (isolation across failing, sorry, and closing branches)
		batchRes, err := lb.TryMany(ctx, root.ID, []string{"skip", "exact Nat.zero", "sorry", "intro a b; omega"}, proofstate.Budget{})
		if err != nil || len(batchRes) != 4 {
			t.Fatalf("TryMany: err=%v len=%d", err, len(batchRes))
		}
		if !batchRes[2].OK || batchRes[2].State == nil || !batchRes[2].State.HasSorry {
			t.Fatalf("expected sorry branch to set HasSorry: %+v", batchRes[2])
		}
		if _, err := lb.VerifyReplay(ctx, batchRes[2].State.ID); !errors.Is(err, proofstate.ErrHasSorry) {
			t.Fatalf("VerifyReplay(sorry) = %v, want ErrHasSorry", err)
		}
		rootAfterMany, err := lb.Goals(ctx, root.ID)
		if err != nil || rootAfterMany.Complete || len(rootAfterMany.Goals) != 1 {
			t.Fatalf("invariant 2 violated after TryMany: err=%v st=%+v", err, rootAfterMany)
		}

		// 6. restore (live) + 7. release + restore (stale)
		if _, err := lb.Restore(ctx, forkID); err != nil {
			t.Fatalf("Restore(live fork): %v", err)
		}
		if err := lb.Release(ctx, forkID); err != nil {
			t.Fatalf("Release(fork): %v", err)
		}
		if _, err := lb.Restore(ctx, forkID); !errors.Is(err, proofstate.ErrStaleState) {
			t.Fatalf("invariant 1 violated: Restore(released) = %v, want ErrStaleState", err)
		}

		// 8. cancel (cancelled request must not leak into next response)
		canceledErr, nextRes, nextErr := lb.CancelProbe(ctx)
		if !errors.Is(canceledErr, context.DeadlineExceeded) {
			t.Fatalf("invariant 3: CancelProbe canceledErr = %v, want DeadlineExceeded", canceledErr)
		}
		if nextErr != nil || !nextRes.OK || nextRes.State == nil || !nextRes.State.Complete || nextRes.Tactic != "rfl" {
			t.Fatalf("invariant 3: next response after cancel failed/leaked: err=%v res=%+v", nextErr, nextRes)
		}
		if _, err := lb.Restore(ctx, root.ID); !errors.Is(err, proofstate.ErrStaleState) {
			t.Fatalf("invariant 1: pre-cancel handle returned %v, want ErrStaleState", err)
		}

		// 9. edit -> ErrInputsChanged
		preEditGoal, err := lb.StartGoal(ctx, "True")
		if err != nil {
			t.Fatalf("StartGoal before edit: %v", err)
		}
		if err := lb.Edit(ctx, 1); err != nil {
			t.Fatalf("Edit: %v", err)
		}
		if err := lb.CheckFreshness(ctx); !errors.Is(err, proofstate.ErrInputsChanged) {
			t.Fatalf("invariant 1: CheckFreshness after edit = %v, want ErrInputsChanged", err)
		}
		if _, err := lb.Restore(ctx, preEditGoal.ID); !errors.Is(err, proofstate.ErrInputsChanged) {
			t.Fatalf("invariant 1: Restore after edit = %v, want ErrInputsChanged", err)
		}

		// 10. rebuild -> refreshed SourcesSHA256, old handle still stale
		b2, err := lb.Rebuild(ctx)
		if err != nil {
			t.Fatalf("Rebuild: %v", err)
		}
		if b2.SourcesSHA256 == b1.SourcesSHA256 {
			t.Fatalf("Rebuild did not change SourcesSHA256 (%s)", b1.SourcesSHA256)
		}
		if _, err := lb.Restore(ctx, preEditGoal.ID); !errors.Is(err, proofstate.ErrStaleState) {
			t.Fatalf("invariant 1: Restore(pre-rebuild) = %v, want ErrStaleState", err)
		}

		// 11. close -> ErrSessionClosed
		if err := lb.Close(); err != nil {
			t.Fatalf("Close: %v", err)
		}
		if _, err := lb.Restore(ctx, preEditGoal.ID); !errors.Is(err, proofstate.ErrSessionClosed) {
			t.Fatalf("invariant 1: Restore(closed) = %v, want ErrSessionClosed", err)
		}

		// 12. reopen -> prior-session handle rejected
		b3, err := lb.Open(ctx)
		if err != nil {
			t.Fatalf("Reopen: %v", err)
		}
		if b3.SourcesSHA256 != b2.SourcesSHA256 {
			t.Fatalf("Reopen binding mismatch: got %s want %s", b3.SourcesSHA256, b2.SourcesSHA256)
		}
		if _, err := lb.Goals(ctx, preEditGoal.ID); err == nil {
			t.Fatalf("invariant 1: prior-session handle succeeded after reopen")
		}
		t.Logf("live Lean 4.37.1 full 12-op lifecycle verified: StatementID=%s BodyID=%s", ev1.StatementID[:16], ev1.BodyID[:16])
	})

	t.Run("LiveMachineRun", func(t *testing.T) {
		m := expft.NewWorkerMachine(expft.WorkerConfig{
			Name:   "FuzzWorkerLiveLean4371",
			MaxOps: 10,
			// Keep live run bounded and fast while still exercising random multi-op sequences.
			Health: ft.Health{MinCases: 100},
			NewBackend: func(ftT *ft.T) expft.WorkerBackend {
				caseDir := ftT.TempDir()
				if err := expft.CopyDir(templateDir, caseDir); err != nil {
					ftT.Fatalf("CopyDir: %v", err)
				}
				return expft.NewLiveBackend(caseDir, tc, expft.FaultConfig{})
			},
		})
		m.Run(t, 5)
	})
}

func TestWorkerSeededFaultShrinkAndReplay(t *testing.T) {
	ctx := t.Context()

	t.Run("LiveProofstateSessionAllowStaleRestore", func(t *testing.T) {
		if os.Getenv("GOLEAN_TEST_RELEASE") != "v4.37.1" {
			t.Skip("set GOLEAN_TEST_RELEASE=v4.37.1")
		}
		fixtureDir := t.TempDir()
		tc, err := expft.BuildLeanFixture(ctx, fixtureDir, "v4.37.1")
		if err != nil {
			t.Fatalf("Lean v4.37.1 fixture unavailable: %v", err)
		}

		// Reusable warm live proofstate.Session wrapper with toggleable AllowStaleRestore fault.
		lb, err := expft.NewReusableLiveBackend(ctx, fixtureDir, tc, expft.FaultConfig{
			AllowStaleRestore: true,
		})
		if err != nil {
			t.Fatalf("NewReusableLiveBackend: %v", err)
		}
		defer lb.Destroy()

		m := expft.NewWorkerMachine(expft.WorkerConfig{
			Name:   "FuzzWorkerSeededStaleRestore",
			MaxOps: 16,
			NewBackend: func(ftT *ft.T) expft.WorkerBackend {
				if err := lb.ResetForExec(ctx); err != nil {
					ftT.Fatalf("ResetForExec: %v", err)
				}
				return lb
			},
		})

		isStaleRestoreFailure := func(r ft.Result) bool {
			return r.Failure != nil && strings.Contains(r.Failure.Message, "invariant 1 violated: stale handle")
		}

		// Use the fast deterministic model of the exact same machine to pick a
		// multi-op failing tape (without slow edit/cancel ops) and verify it
		// reproduces on the live proofstate.Session before shrinking live!
		modelSearch := expft.NewWorkerMachine(expft.WorkerConfig{
			Name:   "FuzzWorkerSeededStaleRestore",
			MaxOps: 16,
			NewBackend: func(_ *ft.T) expft.WorkerBackend {
				return expft.NewModelBackend(expft.FaultConfig{AllowStaleRestore: true})
			},
		})
		hasSlowOp := func(recs []ft.Record) bool {
			for _, r := range recs {
				if r.Name == "edit" || r.Name == "rebuild" || r.Name == "cancel" {
					return true
				}
			}
			return false
		}

		rng := rand.New(rand.NewPCG(20261227, 424242))
		var origTape []byte
		var origRes ft.Result
		for i := 0; i < 2000; i++ {
			buf := make([]byte, 48)
			for j := range buf {
				buf[j] = byte(rng.Uint32())
			}
			mRes := modelSearch.Exec(buf)
			if !isStaleRestoreFailure(mRes) || len(mRes.Records) < 6 || hasSlowOp(mRes.Records) {
				continue
			}
			liveRes := m.Exec(buf)
			if isStaleRestoreFailure(liveRes) && len(liveRes.Records) >= 6 {
				origTape = buf
				origRes = liveRes
				break
			}
		}
		if len(origTape) == 0 {
			t.Fatal("failed to find a multi-op failing tape for seeded AllowStaleRestore fault")
		}

		reducedTape := m.Shrink(origTape, isStaleRestoreFailure)
		reducedRes := m.Exec(reducedTape)
		if !isStaleRestoreFailure(reducedRes) {
			t.Fatalf("reduced tape did not preserve exact failure predicate: %+v", reducedRes.Failure)
		}
		if len(reducedTape) >= len(origTape) && len(reducedRes.Records) >= len(origRes.Records) {
			t.Fatalf("expected shrink reduction: orig=(%d bytes, %d ops) reduced=(%d bytes, %d ops)",
				len(origTape), len(origRes.Records), len(reducedTape), len(reducedRes.Records))
		}

		// Replay token round-trip.
		tok := m.EncodeReplayToken(t.Name(), reducedTape)
		decTest, decData, err := ft.DecodeReplayToken(tok)
		if err != nil {
			t.Fatalf("DecodeReplayToken: %v", err)
		}
		if decTest != t.Name() || !slices.Equal(decData, reducedTape) {
			t.Fatalf("replay token round-trip mismatch: test=%q len=%d", decTest, len(decData))
		}

		// Save both original and reduced tapes to fuzztape/corpus format in t.TempDir().
		corpusDir := filepath.Join(t.TempDir(), "testdata", "fuzz", "FuzzWorkerSeededStaleRestore")
		origPath, err := ftcorpus.Save(corpusDir, origTape)
		if err != nil {
			t.Fatalf("corpus.Save(orig): %v", err)
		}
		redPath, err := ftcorpus.Save(corpusDir, reducedTape)
		if err != nil {
			t.Fatalf("corpus.Save(reduced): %v", err)
		}
		gotOrig, err := ftcorpus.ReadFile(origPath)
		if err != nil || !slices.Equal(gotOrig, origTape) {
			t.Fatalf("corpus.ReadFile(orig): err=%v match=%t", err, slices.Equal(gotOrig, origTape))
		}
		gotRed, err := ftcorpus.ReadFile(redPath)
		if err != nil || !slices.Equal(gotRed, reducedTape) {
			t.Fatalf("corpus.ReadFile(reduced): err=%v match=%t", err, slices.Equal(gotRed, reducedTape))
		}
		seeds, err := ftcorpus.Seeds(corpusDir)
		if err != nil || len(seeds) != 2 {
			t.Fatalf("corpus.Seeds: err=%v count=%d", err, len(seeds))
		}

		// Build challenge.TapeLink and golean.prooftrace/v1 JSON trace artifact.
		link := challenge.NewTapeLink(origTape, reducedTape, tok, redPath, expft.GeneratorRev, 20261227)
		if link.OriginalLen != len(origTape) || link.ReducedLen != len(reducedTape) || link.OriginalSHA256 == "" || link.ReducedSHA256 == "" {
			t.Fatalf("incomplete TapeLink: %+v", link)
		}
		chRes := challenge.Result{
			Name:         "worker_seeded_stale_restore",
			Status:       challenge.StatusRefuted,
			FailureClass: challenge.FailureStaleResult,
			IsMutation:   true,
			Detected:     true,
			Tape:         link,
			Diagnostics:  reducedRes.Failure.Message,
		}
		artPath := filepath.Join(t.TempDir(), "worker_trace_link.json")
		art := expft.BuildTraceArtifact("worker-stale-restore", "worker_lifecycle", nil, link, &chRes)
		if err := expft.WriteTraceArtifact(artPath, art); err != nil {
			t.Fatalf("WriteTraceArtifact: %v", err)
		}
		roundTrip, err := expft.ReadTraceArtifact(artPath)
		if err != nil {
			t.Fatalf("ReadTraceArtifact: %v", err)
		}
		if roundTrip.Schema != expft.ProofTraceSchema || roundTrip.FuzztapeRef == nil || roundTrip.FuzztapeRef.ReplayToken != tok || roundTrip.Tape == nil || roundTrip.Tape.ReducedSHA256 != link.ReducedSHA256 {
			t.Fatalf("trace artifact round-trip mismatch: %+v", roundTrip)
		}

		// Replay reduced tape with seeded fault disabled -> must PASS cleanly on live Lean 4.37.1!
		lb.SetFaults(expft.FaultConfig{AllowStaleRestore: false})
		cleanRes := m.Exec(reducedTape)
		if cleanRes.Failure != nil {
			t.Fatalf("reduced tape should pass with seeded fault disabled, got: %v", cleanRes.Failure)
		}

		origOps := recordNames(origRes.Records)
		redOps := recordNames(reducedRes.Records)
		t.Logf("live proofstate.Session AllowStaleRestore shrink: bytes %d -> %d, ops %d (%v) -> %d (%v), token=%s...",
			len(origTape), len(reducedTape), len(origOps), origOps, len(redOps), redOps, tok[:min(24, len(tok))])
	})

	t.Run("ModelSiblingIsolationAndCancelLeakFaults", func(t *testing.T) {
		cases := []struct {
			name    string
			faults  expft.FaultConfig
			wantSub string
		}{
			{
				name:    "SkipSiblingIsolation",
				faults:  expft.FaultConfig{SkipSiblingIsolation: true},
				wantSub: "invariant 2 violated",
			},
			{
				name:    "LeakCancelledResponse",
				faults:  expft.FaultConfig{LeakCancelledResponse: true},
				wantSub: "invariant 3 violated: cancelled request leaked",
			},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				faults := tc.faults
				m := expft.NewWorkerMachine(expft.WorkerConfig{
					Name:   "FuzzWorker" + tc.name,
					MaxOps: 24,
					NewBackend: func(_ *ft.T) expft.WorkerBackend {
						return expft.NewModelBackend(faults)
					},
				})
				pred := func(r ft.Result) bool {
					return r.Failure != nil && strings.Contains(r.Failure.Message, tc.wantSub)
				}
				rng := rand.New(rand.NewPCG(777, 999))
				var orig []byte
				var origRes ft.Result
				for i := 0; i < 1000; i++ {
					buf := make([]byte, 96)
					for j := range buf {
						buf[j] = byte(rng.Uint32())
					}
					res := m.Exec(buf)
					if pred(res) && len(res.Records) >= 5 {
						orig = buf
						origRes = res
						break
					}
				}
				if len(orig) == 0 {
					t.Fatalf("did not trigger seeded fault %s", tc.name)
				}
				reduced := m.Shrink(orig, pred)
				redRes := m.Exec(reduced)
				if !pred(redRes) {
					t.Fatalf("reduced tape did not preserve %s: %+v", tc.name, redRes.Failure)
				}
				if len(reduced) >= len(orig) && len(redRes.Records) >= len(origRes.Records) {
					t.Fatalf("expected shrink for %s: orig=(%dB,%d ops) reduced=(%dB,%d ops)",
						tc.name, len(orig), len(origRes.Records), len(reduced), len(redRes.Records))
				}
				// Verify passes when fault disabled.
				faults = expft.FaultConfig{}
				cleanRes := m.Exec(reduced)
				if cleanRes.Failure != nil {
					t.Fatalf("clean replay failed for %s: %v", tc.name, cleanRes.Failure)
				}
				t.Logf("%s shrink: bytes %d -> %d, ops %d -> %d (%v)",
					tc.name, len(orig), len(reduced), len(origRes.Records), len(redRes.Records), recordNames(redRes.Records))
			})
		}
	})
}

func recordNames(recs []ft.Record) []string {
	out := make([]string, len(recs))
	for i, r := range recs {
		out[i] = r.Name
	}
	return out
}
