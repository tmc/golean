package fuzztape

import (
	"context"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"time"

	ft "github.com/tmc/fuzztape"
	"github.com/tmc/golean/exp/internal/axioms"
	"github.com/tmc/golean/exp/proofstate"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

// FaultConfig enables deliberate seeded faults in a WorkerBackend for testing
// that the stateful machine catches, shrinks, and replays each invariant breach.
type FaultConfig struct {
	// AllowStaleRestore returns a cached State with nil error when Restore is
	// called on a stale handle instead of propagating ErrStaleState.
	AllowStaleRestore bool

	// SkipSiblingIsolation mutates a sibling handle's cached goals when Try or
	// TryMany runs on another handle.
	SkipSiblingIsolation bool

	// LeakCancelledResponse causes the next fresh request after CancelProbe to
	// return a mismatched response from the cancelled request.
	LeakCancelledResponse bool
}

// WorkerBackend abstracts the GoLean proofstate worker lifecycle so the same
// fuzztape.Machine can run against both live Lean 4.37.1 sessions and a fast
// deterministic reference model.
type WorkerBackend interface {
	Open(ctx context.Context) (proofstate.Binding, error)
	CheckFreshness(ctx context.Context) error
	StartGoal(ctx context.Context, stmt string) (proofstate.State, error)
	Goals(ctx context.Context, id proofstate.StateID) (proofstate.State, error)
	Fork(ctx context.Context, id proofstate.StateID) (proofstate.StateID, error)
	Try(ctx context.Context, id proofstate.StateID, tactic string, b proofstate.Budget) (proofstate.StepResult, error)
	TryMany(ctx context.Context, id proofstate.StateID, tactics []string, b proofstate.Budget) ([]proofstate.StepResult, error)
	Restore(ctx context.Context, id proofstate.StateID) (proofstate.State, error)
	Release(ctx context.Context, ids ...proofstate.StateID) error
	CancelProbe(ctx context.Context) (canceledErr error, nextRes proofstate.StepResult, nextErr error)
	Edit(ctx context.Context, seq int) error
	Rebuild(ctx context.Context) (proofstate.Binding, error)
	Script(id proofstate.StateID) ([]string, error)
	VerifyReplay(ctx context.Context, id proofstate.StateID) (proofstate.ReplayEvidence, error)
	VerifyIndependent(ctx context.Context, stmt string, script []string) (proofstate.ReplayEvidence, error)
	Close() error
}

// WorkerConfig configures a stateful worker lifecycle machine.
type WorkerConfig struct {
	// Name sets the fuzztape.Machine Name (optional).
	Name string
	// MaxOps bounds operations decoded per tape (defaults to 24).
	MaxOps int
	// Health configures fuzztape health checks.
	Health ft.Health
	// NewBackend constructs a fresh backend for each execution.
	NewBackend func(t *ft.T) WorkerBackend
	// VerifyFreshWorker enables full independent proofstate.VerifyScript checks
	// in addition to Session.VerifyReplay on closed proofs.
	VerifyFreshWorker bool
}

type trackedHandle struct {
	id       proofstate.StateID
	stmt     string
	goals    []proofstate.Goal
	complete bool
	hasSorry bool
	verified bool
	siblings []proofstate.StateID
	script   []string
}

type staleHandle struct {
	id     proofstate.StateID
	reason string
}

// WorkerState tracks the shadow model for one execution of [NewWorkerMachine].
type WorkerState struct {
	ctx               context.Context
	backend           WorkerBackend
	verifyFreshWorker bool

	open          bool
	everOpened    bool
	dirty         bool
	editSeq       int
	binding       proofstate.Binding
	live          map[proofstate.StateID]*trackedHandle
	liveOrder     []proofstate.StateID
	stale         []staleHandle
	verifiedCount int
	cancelChecked int
	opCounts      map[string]int
}

// String formats a compact summary for fuzztape failure reports.
func (s *WorkerState) String() string {
	if s == nil {
		return "<nil>"
	}
	return fmt.Sprintf("open=%t dirty=%t live=%d stale=%d verified=%d cancels=%d",
		s.open, s.dirty, len(s.live), len(s.stale), s.verifiedCount, s.cancelChecked)
}

func (s *WorkerState) addLive(h *trackedHandle) {
	if _, exists := s.live[h.id]; !exists {
		s.liveOrder = append(s.liveOrder, h.id)
	}
	s.live[h.id] = h
}

func (s *WorkerState) retireLive(id proofstate.StateID, reason string) {
	delete(s.live, id)
	s.liveOrder = slices.DeleteFunc(s.liveOrder, func(x proofstate.StateID) bool { return x == id })
	s.stale = append(s.stale, staleHandle{id: id, reason: reason})
}

func (s *WorkerState) retireAllLive(reason string) {
	for _, id := range s.liveOrder {
		s.stale = append(s.stale, staleHandle{id: id, reason: reason})
	}
	clear(s.live)
	s.liveOrder = s.liveOrder[:0]
}

func (s *WorkerState) liveIDs() []proofstate.StateID {
	return s.liveOrder
}

var workerGoals = []string{
	"∀ (a b : Nat), a + b = b + a ∧ a + 0 = a",
	"∀ (n : Nat), n + 0 = n",
	"2 + 2 = 4",
}

var workerTactics = []string{
	"skip",
	"intro a b",
	"intro a b; constructor",
	"intro a b; omega",
	"intro n; rfl",
	"rfl",
	"exact Nat.zero",
	"sorry",
}

// NewWorkerMachine returns a fuzztape.Machine exercising the full GoLean worker
// lifecycle (open, check, fork, try, try_many, cancel, edit, rebuild, restore,
// release, close, reopen) and enforcing all four worker invariants.
func NewWorkerMachine(cfg WorkerConfig) ft.Machine[*WorkerState] {
	maxOps := cfg.MaxOps
	if maxOps <= 0 {
		maxOps = 24
	}
	return ft.Machine[*WorkerState]{
		Name:   cfg.Name,
		MaxOps: maxOps,
		Health: cfg.Health,
		Init: func(t *ft.T) *WorkerState {
			b := cfg.NewBackend(t)
			s := &WorkerState{
				ctx:               context.Background(),
				backend:           b,
				verifyFreshWorker: cfg.VerifyFreshWorker,
				live:              make(map[proofstate.StateID]*trackedHandle),
				opCounts:          make(map[string]int),
			}
			t.Cleanup(func() {
				_ = b.Close()
			})
			return s
		},
		Ops: []ft.Op[*WorkerState]{
			{
				Name:   "open",
				Weight: 4,
				When:   func(s *WorkerState) bool { return !s.open && !s.everOpened },
				Apply: func(t *ft.T, s *WorkerState) {
					s.opCounts["open"]++
					b, err := s.backend.Open(s.ctx)
					if err != nil {
						t.Fatalf("open failed: %v", err)
					}
					if b.Toolchain.Release == "" || b.BuildSHA256 == "" || b.SourcesSHA256 == "" {
						t.Fatalf("open returned incomplete binding: %+v", b)
					}
					s.open = true
					s.everOpened = true
					s.dirty = false
					s.binding = b
				},
			},
			{
				Name:   "check",
				Weight: 5,
				When:   func(s *WorkerState) bool { return s.open && !s.dirty },
				Apply: func(t *ft.T, s *WorkerState) {
					s.opCounts["check"]++
					// If there are no live handles (or coin flip), start a new goal.
					if len(s.liveOrder) == 0 || (len(s.liveOrder) < 6 && t.Bool()) {
						stmt := ft.Pick(t.Tape, workerGoals)
						t.RecordArgs("start:" + stmt)
						st, err := s.backend.StartGoal(s.ctx, stmt)
						if err != nil {
							t.Fatalf("start_goal(%q) failed: %v", stmt, err)
						}
						if st.ID == "" || len(st.Goals) == 0 {
							t.Fatalf("start_goal(%q) returned empty state: %+v", stmt, st)
						}
						s.addLive(&trackedHandle{
							id:       st.ID,
							stmt:     stmt,
							goals:    cloneGoals(st.Goals),
							complete: st.Complete,
							hasSorry: st.HasSorry,
						})
						return
					}

					// Inspect a live handle via Goals and verify closed proofs via VerifyReplay.
					id := ft.Pick(t.Tape, s.liveOrder)
					h := s.live[id]
					t.RecordArgs("goals:" + string(id))
					st, err := s.backend.Goals(s.ctx, id)
					if err != nil {
						t.Fatalf("goals(%s) failed: %v", id, err)
					}
					if !goalsEqual(st.Goals, h.goals) || st.Complete != h.complete || st.HasSorry != h.hasSorry {
						t.Fatalf("invariant 2 violated: handle %s goals drifted: got=%+v want=%+v", id, st.Goals, h.goals)
					}
					if h.complete && !h.hasSorry && !h.verified {
						verifyClosedHandle(t, s, h)
					}
				},
			},
			{
				Name:   "fork",
				Weight: 4,
				When:   func(s *WorkerState) bool { return s.open && !s.dirty && len(s.liveOrder) > 0 && len(s.liveOrder) < 16 },
				Apply: func(t *ft.T, s *WorkerState) {
					s.opCounts["fork"]++
					parentID := ft.Pick(t.Tape, s.liveOrder)
					parent := s.live[parentID]
					t.RecordArgs(string(parentID))
					forkID, err := s.backend.Fork(s.ctx, parentID)
					if err != nil {
						t.Fatalf("fork(%s) failed: %v", parentID, err)
					}
					if forkID == "" || forkID == parentID {
						t.Fatalf("fork(%s) returned invalid handle %q", parentID, forkID)
					}
					forkState, err := s.backend.Goals(s.ctx, forkID)
					if err != nil {
						t.Fatalf("goals(fork %s) failed: %v", forkID, err)
					}
					if !goalsEqual(forkState.Goals, parent.goals) {
						t.Fatalf("invariant 2 violated: fork %s goals differ from parent %s", forkID, parentID)
					}
					parent.siblings = append(parent.siblings, forkID)
					s.addLive(&trackedHandle{
						id:       forkID,
						stmt:     parent.stmt,
						goals:    cloneGoals(parent.goals),
						complete: parent.complete,
						hasSorry: parent.hasSorry,
						siblings: []proofstate.StateID{parentID},
						script:   slices.Clone(parent.script),
					})
				},
			},
			{
				Name:   "try",
				Weight: 5,
				When:   func(s *WorkerState) bool { return s.open && !s.dirty && len(s.liveOrder) > 0 },
				Apply: func(t *ft.T, s *WorkerState) {
					s.opCounts["try"]++
					id := ft.Pick(t.Tape, s.liveOrder)
					tac := ft.Pick(t.Tape, workerTactics)
					t.RecordArgs(fmt.Sprintf("%s:%q", id, tac))
					parent := s.live[id]
					beforeGoals := cloneGoals(parent.goals)

					res, err := s.backend.Try(s.ctx, id, tac, proofstate.Budget{})
					if err != nil {
						t.Fatalf("try(%s, %q) failed: %v", id, tac, err)
					}

					// Invariant 2: parent handle and any sibling must remain unchanged.
					afterParent, err := s.backend.Goals(s.ctx, id)
					if err != nil {
						t.Fatalf("goals(%s) after try failed: %v", id, err)
					}
					if !goalsEqual(afterParent.Goals, beforeGoals) {
						t.Fatalf("invariant 2 violated: parent %s mutated by try(%q): before=%+v after=%+v", id, tac, beforeGoals, afterParent.Goals)
					}
					checkSiblingsUnchanged(t, s, id)

					if res.OK && res.State != nil {
						child := &trackedHandle{
							id:       res.State.ID,
							stmt:     parent.stmt,
							goals:    cloneGoals(res.State.Goals),
							complete: res.State.Complete,
							hasSorry: res.State.HasSorry,
							script:   append(slices.Clone(parent.script), tac),
						}
						if len(s.liveOrder) < 16 {
							s.addLive(child)
						}
						if child.complete {
							if child.hasSorry {
								if _, err := s.backend.VerifyReplay(s.ctx, child.id); !errors.Is(err, proofstate.ErrHasSorry) {
									t.Fatalf("invariant 4 violated: sorry proof %s was not rejected with ErrHasSorry (got %v)", child.id, err)
								}
							} else {
								verifyClosedHandle(t, s, child)
							}
						}
					}
				},
			},
			{
				Name:   "try_many",
				Weight: 3,
				When:   func(s *WorkerState) bool { return s.open && !s.dirty && len(s.liveOrder) > 0 },
				Apply: func(t *ft.T, s *WorkerState) {
					s.opCounts["try_many"]++
					id := ft.Pick(t.Tape, s.liveOrder)
					parent := s.live[id]
					beforeGoals := cloneGoals(parent.goals)
					batch := []string{"skip", "intro a b", "exact Nat.zero", "sorry", "rfl"}
					t.RecordArgs(string(id))

					results, err := s.backend.TryMany(s.ctx, id, batch, proofstate.Budget{})
					if err != nil {
						t.Fatalf("try_many(%s) failed: %v", id, err)
					}
					if len(results) != len(batch) {
						t.Fatalf("try_many(%s) returned %d results, want %d", id, len(results), len(batch))
					}

					// Invariant 2: parent and siblings must be strictly isolated across the batch.
					afterParent, err := s.backend.Goals(s.ctx, id)
					if err != nil {
						t.Fatalf("goals(%s) after try_many failed: %v", id, err)
					}
					if !goalsEqual(afterParent.Goals, beforeGoals) {
						t.Fatalf("invariant 2 violated: parent %s mutated by try_many", id)
					}
					checkSiblingsUnchanged(t, s, id)

					for i, res := range results {
						if !res.OK || res.State == nil {
							continue
						}
						child := &trackedHandle{
							id:       res.State.ID,
							stmt:     parent.stmt,
							goals:    cloneGoals(res.State.Goals),
							complete: res.State.Complete,
							hasSorry: res.State.HasSorry,
							script:   append(slices.Clone(parent.script), batch[i]),
						}
						if len(s.liveOrder) < 16 {
							s.addLive(child)
						}
						if child.complete && !child.hasSorry {
							verifyClosedHandle(t, s, child)
						}
					}
				},
			},
			{
				Name:   "cancel",
				Weight: 2,
				When:   func(s *WorkerState) bool { return s.open && !s.dirty },
				Apply: func(t *ft.T, s *WorkerState) {
					s.opCounts["cancel"]++
					var priorID proofstate.StateID
					if len(s.liveOrder) > 0 {
						priorID = s.liveOrder[0]
					}
					canceledErr, nextRes, nextErr := s.backend.CancelProbe(s.ctx)
					if !errors.Is(canceledErr, context.DeadlineExceeded) && !errors.Is(canceledErr, context.Canceled) {
						t.Fatalf("invariant 3 violated: cancelled request returned %v, want context cancellation", canceledErr)
					}
					s.retireAllLive("post_cancel")
					// Invariant 1: pre-cancel handle must not succeed.
					if priorID != "" {
						if _, err := s.backend.Goals(s.ctx, priorID); !isStaleOrClosedErr(err) {
							t.Fatalf("invariant 1 violated: pre-cancel handle %s returned %v, want stale error", priorID, err)
						}
					}
					// Invariant 3: next fresh request after restart must not receive a leaked cancelled response.
					if nextErr != nil {
						t.Fatalf("invariant 3 violated: fresh request after cancel failed: %v", nextErr)
					}
					if !nextRes.OK || nextRes.State == nil || !nextRes.State.Complete || len(nextRes.State.Goals) != 0 || nextRes.Tactic != "rfl" {
						t.Fatalf("invariant 3 violated: cancelled request leaked into next response: %+v", nextRes)
					}
					s.cancelChecked++
				},
			},
			{
				Name:   "edit",
				Weight: 2,
				When:   func(s *WorkerState) bool { return s.open && !s.dirty },
				Apply: func(t *ft.T, s *WorkerState) {
					s.opCounts["edit"]++
					s.editSeq++
					t.RecordArgs(fmt.Sprintf("edit_%d", s.editSeq))
					if err := s.backend.Edit(s.ctx, s.editSeq); err != nil {
						t.Fatalf("edit %d failed: %v", s.editSeq, err)
					}
					s.dirty = true
					var priorID proofstate.StateID
					if len(s.liveOrder) > 0 {
						priorID = s.liveOrder[0]
					}
					s.retireAllLive("post_edit")
					// Invariant 1: freshness check and pre-edit handle must fail with ErrInputsChanged.
					if err := s.backend.CheckFreshness(s.ctx); !errors.Is(err, proofstate.ErrInputsChanged) {
						t.Fatalf("invariant 1 violated: CheckFreshness after edit = %v, want ErrInputsChanged", err)
					}
					if priorID != "" {
						if _, err := s.backend.Goals(s.ctx, priorID); !errors.Is(err, proofstate.ErrInputsChanged) {
							t.Fatalf("invariant 1 violated: pre-edit handle %s returned %v, want ErrInputsChanged", priorID, err)
						}
					}
				},
			},
			{
				Name:   "rebuild",
				Weight: 4,
				When:   func(s *WorkerState) bool { return s.open && s.dirty },
				Apply: func(t *ft.T, s *WorkerState) {
					s.opCounts["rebuild"]++
					oldSrc := s.binding.SourcesSHA256
					b, err := s.backend.Rebuild(s.ctx)
					if err != nil {
						t.Fatalf("rebuild failed: %v", err)
					}
					if b.SourcesSHA256 == oldSrc {
						t.Fatalf("invariant 1 violated: rebuild did not update SourcesSHA256 (%s)", oldSrc)
					}
					s.binding = b
					s.dirty = false
					// Invariant 1: any pre-rebuild stale handle must still be rejected.
					if len(s.stale) > 0 {
						sh := s.stale[len(s.stale)-1]
						if _, err := s.backend.Goals(s.ctx, sh.id); !isStaleOrClosedErr(err) {
							t.Fatalf("invariant 1 violated: stale handle %s (%s) succeeded after rebuild: err=%v", sh.id, sh.reason, err)
						}
					}
				},
			},
			{
				Name:   "restore",
				Weight: 4,
				When:   func(s *WorkerState) bool { return s.everOpened && (len(s.liveOrder) > 0 || len(s.stale) > 0) },
				Apply: func(t *ft.T, s *WorkerState) {
					s.opCounts["restore"]++
					// Prefer probing a stale handle whenever available (or coin flip if live also exist).
					probeStale := len(s.stale) > 0 && (!s.open || s.dirty || len(s.liveOrder) == 0 || t.Bool())
					if probeStale {
						sh := ft.Pick(t.Tape, s.stale)
						t.RecordArgs(fmt.Sprintf("stale:%s(%s)", sh.id, sh.reason))
						st, err := s.backend.Restore(s.ctx, sh.id)
						if err == nil {
							t.Fatalf("invariant 1 violated: stale handle %s (%s) returned success on restore: %+v", sh.id, sh.reason, st)
						}
						if !isStaleOrClosedErr(err) {
							t.Fatalf("invariant 1 violated: stale handle %s (%s) returned unexpected error %v", sh.id, sh.reason, err)
						}
						return
					}
					id := ft.Pick(t.Tape, s.liveOrder)
					h := s.live[id]
					t.RecordArgs("live:" + string(id))
					st, err := s.backend.Restore(s.ctx, id)
					if err != nil {
						t.Fatalf("restore(live %s) failed: %v", id, err)
					}
					if !goalsEqual(st.Goals, h.goals) || st.Complete != h.complete || st.HasSorry != h.hasSorry {
						t.Fatalf("invariant 2 violated: restore(%s) returned drifted goals", id)
					}
				},
			},
			{
				Name:   "release",
				Weight: 4,
				When:   func(s *WorkerState) bool { return s.open && !s.dirty && len(s.liveOrder) > 0 },
				Apply: func(t *ft.T, s *WorkerState) {
					s.opCounts["release"]++
					id := ft.Pick(t.Tape, s.liveOrder)
					t.RecordArgs(string(id))
					if err := s.backend.Release(s.ctx, id); err != nil {
						t.Fatalf("release(%s) failed: %v", id, err)
					}
					s.retireLive(id, "released")
					// Any surviving sibling must remain intact.
					checkSiblingsUnchanged(t, s, id)
				},
			},
			{
				Name:   "close",
				Weight: 2,
				When:   func(s *WorkerState) bool { return s.open },
				Apply: func(t *ft.T, s *WorkerState) {
					s.opCounts["close"]++
					var priorID proofstate.StateID
					if len(s.liveOrder) > 0 {
						priorID = s.liveOrder[0]
					}
					if err := s.backend.Close(); err != nil {
						t.Fatalf("close failed: %v", err)
					}
					s.open = false
					s.retireAllLive("closed")
					// Invariant 1: closed session must reject StartGoal and stale handles with ErrSessionClosed.
					if _, err := s.backend.StartGoal(s.ctx, "True"); !errors.Is(err, proofstate.ErrSessionClosed) {
						t.Fatalf("invariant 1 violated: StartGoal after close = %v, want ErrSessionClosed", err)
					}
					if priorID != "" {
						if _, err := s.backend.Goals(s.ctx, priorID); !errors.Is(err, proofstate.ErrSessionClosed) {
							t.Fatalf("invariant 1 violated: Goals(%s) after close = %v, want ErrSessionClosed", priorID, err)
						}
					}
				},
			},
			{
				Name:   "reopen",
				Weight: 4,
				When:   func(s *WorkerState) bool { return !s.open && s.everOpened },
				Apply: func(t *ft.T, s *WorkerState) {
					s.opCounts["reopen"]++
					if s.dirty {
						// Rebuild before reopening if the previous session edited files without rebuilding.
						if _, err := s.backend.Rebuild(s.ctx); err != nil {
							t.Fatalf("rebuild before reopen failed: %v", err)
						}
						s.dirty = false
					}
					b, err := s.backend.Open(s.ctx)
					if err != nil {
						t.Fatalf("reopen failed: %v", err)
					}
					s.open = true
					s.binding = b
					// Invariant 1: handles from the previous session cannot succeed after reopen.
					if len(s.stale) > 0 {
						sh := s.stale[len(s.stale)-1]
						if _, err := s.backend.Goals(s.ctx, sh.id); !isStaleOrClosedErr(err) {
							t.Fatalf("invariant 1 violated: prior-session handle %s succeeded after reopen: err=%v", sh.id, err)
						}
					}
				},
			},
		},
		Check: func(t *ft.T, s *WorkerState) {
			if len(s.live) != len(s.liveOrder) {
				t.Fatalf("shadow model live handle mismatch: map=%d order=%d", len(s.live), len(s.liveOrder))
			}
			// Verify no handle is simultaneously live and stale.
			for _, sh := range s.stale {
				if _, ok := s.live[sh.id]; ok {
					t.Fatalf("invariant 1 violated: handle %s present in both live and stale (%s)", sh.id, sh.reason)
				}
			}
			// Verify sibling forks stay isolated on every step while open and fresh.
			if s.open && !s.dirty {
				for _, id := range s.liveOrder {
					h := s.live[id]
					if len(h.siblings) == 0 {
						continue
					}
					st, err := s.backend.Goals(s.ctx, id)
					if err != nil {
						t.Fatalf("check goals(sibling %s): %v", id, err)
					}
					if !goalsEqual(st.Goals, h.goals) {
						t.Fatalf("invariant 2 violated: sibling %s drifted after step", id)
					}
				}
			}
		},
	}
}

func verifyClosedHandle(t *ft.T, s *WorkerState, h *trackedHandle) {
	t.Helper()
	ev, err := s.backend.VerifyReplay(s.ctx, h.id)
	if err != nil {
		t.Fatalf("invariant 4 violated: VerifyReplay(%s) failed: %v", h.id, err)
	}
	if !ev.Verified || !ev.FreshProcessOK || ev.KernelStatus != "proved" || len(ev.PolicyViolations) != 0 {
		t.Fatalf("invariant 4 violated: VerifyReplay(%s) not verified: %+v", h.id, ev)
	}
	if s.verifyFreshWorker {
		script, err := s.backend.Script(h.id)
		if err != nil {
			t.Fatalf("invariant 4 violated: Script(%s) failed: %v", h.id, err)
		}
		ev2, err := s.backend.VerifyIndependent(s.ctx, h.stmt, script)
		if err != nil {
			t.Fatalf("invariant 4 violated: fresh worker replay(%s) failed: %v", h.id, err)
		}
		if !ev2.Verified || !ev2.FreshProcessOK || ev2.KernelStatus != "proved" || ev2.StatementID != ev.StatementID {
			t.Fatalf("invariant 4 violated: fresh worker mismatch for %s: got=%+v want StatementID=%s", h.id, ev2, ev.StatementID)
		}
	}
	h.verified = true
	s.verifiedCount++
}

func checkSiblingsUnchanged(t *ft.T, s *WorkerState, changedID proofstate.StateID) {
	t.Helper()
	for _, id := range s.liveOrder {
		if id == changedID {
			continue
		}
		h := s.live[id]
		if !slices.Contains(h.siblings, changedID) {
			continue
		}
		st, err := s.backend.Goals(s.ctx, id)
		if err != nil {
			t.Fatalf("goals(sibling %s) failed: %v", id, err)
		}
		if !goalsEqual(st.Goals, h.goals) {
			t.Fatalf("invariant 2 violated: sibling %s mutated when %s changed", id, changedID)
		}
	}
}

func isStaleOrClosedErr(err error) bool {
	return errors.Is(err, proofstate.ErrStaleState) ||
		errors.Is(err, proofstate.ErrInputsChanged) ||
		errors.Is(err, proofstate.ErrSessionClosed) ||
		errors.Is(err, proofstate.ErrInvalidHandle)
}

func cloneGoals(gs []proofstate.Goal) []proofstate.Goal {
	if gs == nil {
		return nil
	}
	out := make([]proofstate.Goal, len(gs))
	for i, g := range gs {
		out[i] = g
		if g.Hyps != nil {
			out[i].Hyps = make([]proofstate.Hypothesis, len(g.Hyps))
			for j, h := range g.Hyps {
				out[i].Hyps[j] = h
				if h.Value != nil {
					v := *h.Value
					out[i].Hyps[j].Value = &v
				}
			}
		}
		out[i].MVars = slices.Clone(g.MVars)
	}
	return out
}

func goalsEqual(a, b []proofstate.Goal) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].MVarID != b[i].MVarID || a[i].Tag != b[i].Tag || a[i].Target != b[i].Target {
			return false
		}
		if len(a[i].Hyps) != len(b[i].Hyps) {
			return false
		}
		for j := range a[i].Hyps {
			ha, hb := a[i].Hyps[j], b[i].Hyps[j]
			if ha.FVarID != hb.FVarID || ha.UserName != hb.UserName || ha.Type != hb.Type || ha.IsLet != hb.IsLet {
				return false
			}
			if (ha.Value == nil) != (hb.Value == nil) {
				return false
			}
			if ha.Value != nil && *ha.Value != *hb.Value {
				return false
			}
		}
	}
	return true
}

// BuildLeanFixture initializes and builds a minimal Lean fixture project in
// root for release (for example "v4.37.1").
func BuildLeanFixture(ctx context.Context, root, release string) (toolchain.Toolchain, error) {
	files := map[string]string{
		"lean-toolchain": "leanprover/lean4:" + release + "\n",
		"lakefile.toml":  "name = \"demo\"\n[[lean_lib]]\nname = \"Base\"\n[[lean_lib]]\nname = \"Demo\"\n",
		"Base.lean": `axiom customFact : True
theorem sorryLemma : False := by sorry
theorem baseComm (a b : Nat) : a + b = b + a := by omega
`,
		"Demo.lean": `import Base
theorem demoFact : True := customFact
def double (n : Nat) : Nat := n + n
def slowTree : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => slowTree n (acc * 2 + 1) + slowTree n (acc * 2 + 2)
`,
	}
	for name, content := range files {
		if err := os.WriteFile(filepath.Join(root, name), []byte(content), 0600); err != nil {
			return toolchain.Toolchain{}, fmt.Errorf("write %s: %w", name, err)
		}
	}
	tc, err := toolchain.Subprocess(ctx, root)
	if err != nil {
		return toolchain.Toolchain{}, fmt.Errorf("select Lean %s toolchain: %w", release, err)
	}
	if _, err := lake.Build(ctx, tc, root, lake.BuildOptions{}, "Demo"); err != nil {
		return toolchain.Toolchain{}, fmt.Errorf("lake build Demo (%s): %w", release, err)
	}
	return tc, nil
}

// CopyDir recursively copies src into dst, preserving pre-built .lake artifacts
// so each live test case gets an isolated writable project quickly.
func CopyDir(src, dst string) error {
	return filepath.WalkDir(src, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		rel, err := filepath.Rel(src, path)
		if err != nil {
			return err
		}
		target := filepath.Join(dst, rel)
		if d.IsDir() {
			return os.MkdirAll(target, 0750)
		}
		info, err := d.Info()
		if err != nil {
			return err
		}
		if info.Mode()&os.ModeSymlink != 0 {
			link, err := os.Readlink(path)
			if err != nil {
				return err
			}
			return os.Symlink(link, target)
		}
		in, err := os.Open(path)
		if err != nil {
			return err
		}
		defer in.Close()
		out, err := os.OpenFile(target, os.O_CREATE|os.O_WRONLY|os.O_TRUNC, info.Mode().Perm())
		if err != nil {
			return err
		}
		if _, err := io.Copy(out, in); err != nil {
			_ = out.Close()
			return err
		}
		if err := out.Close(); err != nil {
			return err
		}
		return os.Chtimes(target, info.ModTime(), info.ModTime())
	})
}

// LiveBackend wraps a real proofstate.Session on a disposable Lean project
// directory, with optional seeded faults for shrink-and-replay tests.
type LiveBackend struct {
	root         string
	tc           toolchain.Toolchain
	faults       FaultConfig
	reuseSession bool

	sess          *proofstate.Session
	logicalClosed bool
	trackedIDs    []proofstate.StateID
	cachedStates  map[proofstate.StateID]proofstate.State
	siblings      map[proofstate.StateID]proofstate.StateID
	corrupted     map[proofstate.StateID]bool
	demoOrig      []byte
}

// NewLiveBackend constructs a LiveBackend rooted at a disposable Lean project.
func NewLiveBackend(root string, tc toolchain.Toolchain, faults FaultConfig) *LiveBackend {
	orig, _ := os.ReadFile(filepath.Join(root, "Demo.lean"))
	return &LiveBackend{
		root:         root,
		tc:           tc,
		faults:       faults,
		cachedStates: make(map[proofstate.StateID]proofstate.State),
		siblings:     make(map[proofstate.StateID]proofstate.StateID),
		corrupted:    make(map[proofstate.StateID]bool),
		demoOrig:     orig,
	}
}

// NewReusableLiveBackend creates a LiveBackend that keeps one warm
// proofstate.Session across executions (releasing handles between runs) so
// live shrinking completes in seconds instead of respawning Lean on every try.
func NewReusableLiveBackend(ctx context.Context, root string, tc toolchain.Toolchain, faults FaultConfig) (*LiveBackend, error) {
	lb := NewLiveBackend(root, tc, faults)
	lb.reuseSession = true
	sess, err := proofstate.Open(ctx, root, proofstate.OpenOptions{
		Modules:   []string{"Demo"},
		UseCache:  true,
		Toolchain: &tc,
		Budget:    proofstate.Budget{MaxStates: 256, MaxDepth: 32},
	})
	if err != nil {
		return nil, err
	}
	lb.sess = sess
	lb.logicalClosed = true
	return lb, nil
}

// SetFaults updates the active seeded fault configuration on lb.
func (lb *LiveBackend) SetFaults(faults FaultConfig) {
	lb.faults = faults
}

// ResetForExec prepares a reusable LiveBackend for the next Machine.Exec run.
func (lb *LiveBackend) ResetForExec(ctx context.Context) error {
	if lb.sess != nil && len(lb.trackedIDs) > 0 {
		_ = lb.sess.Release(ctx, lb.trackedIDs...)
	}
	lb.trackedIDs = lb.trackedIDs[:0]
	clear(lb.cachedStates)
	clear(lb.siblings)
	clear(lb.corrupted)
	lb.logicalClosed = true
	if lb.sess == nil {
		return nil
	}
	if err := lb.sess.CheckFreshness(ctx); err != nil {
		if len(lb.demoOrig) > 0 {
			_ = os.WriteFile(filepath.Join(lb.root, "Demo.lean"), lb.demoOrig, 0600)
			_, _ = lake.Build(ctx, lb.tc, lb.root, lake.BuildOptions{}, "Demo")
		}
		return lb.sess.Restart(ctx)
	}
	return nil
}

// Destroy permanently closes the underlying proofstate.Session.
func (lb *LiveBackend) Destroy() error {
	if lb.sess != nil {
		err := lb.sess.Close()
		lb.sess = nil
		return err
	}
	return nil
}

func (lb *LiveBackend) Open(ctx context.Context) (proofstate.Binding, error) {
	if lb.reuseSession && lb.sess != nil {
		if err := lb.sess.CheckFreshness(ctx); err != nil {
			if err := lb.sess.Restart(ctx); err != nil {
				return proofstate.Binding{}, err
			}
		}
		lb.logicalClosed = false
		return lb.sess.Binding(), nil
	}
	sess, err := proofstate.Open(ctx, lb.root, proofstate.OpenOptions{
		Modules:   []string{"Demo"},
		UseCache:  true,
		Toolchain: &lb.tc,
		Budget:    proofstate.Budget{MaxStates: 256, MaxDepth: 32},
	})
	if err != nil {
		return proofstate.Binding{}, err
	}
	lb.sess = sess
	lb.logicalClosed = false
	return sess.Binding(), nil
}

func (lb *LiveBackend) CheckFreshness(ctx context.Context) error {
	if lb.sess == nil || lb.logicalClosed {
		return proofstate.ErrSessionClosed
	}
	return lb.sess.CheckFreshness(ctx)
}

func (lb *LiveBackend) StartGoal(ctx context.Context, stmt string) (proofstate.State, error) {
	if lb.sess == nil || lb.logicalClosed {
		return proofstate.State{}, proofstate.ErrSessionClosed
	}
	st, err := lb.sess.StartGoal(ctx, stmt)
	if err == nil {
		lb.trackedIDs = append(lb.trackedIDs, st.ID)
		lb.cachedStates[st.ID] = st
	}
	return st, err
}

func (lb *LiveBackend) Goals(ctx context.Context, id proofstate.StateID) (proofstate.State, error) {
	if lb.sess == nil || lb.logicalClosed {
		return proofstate.State{}, proofstate.ErrSessionClosed
	}
	st, err := lb.sess.Goals(ctx, id)
	if err != nil {
		return proofstate.State{}, err
	}
	if lb.faults.SkipSiblingIsolation && lb.corrupted[id] && len(st.Goals) > 0 {
		st.Goals[0].Target = "False /* corrupted sibling */"
	}
	return st, nil
}

func (lb *LiveBackend) Fork(ctx context.Context, id proofstate.StateID) (proofstate.StateID, error) {
	if lb.sess == nil || lb.logicalClosed {
		return "", proofstate.ErrSessionClosed
	}
	fid, err := lb.sess.Fork(ctx, id)
	if err == nil {
		lb.trackedIDs = append(lb.trackedIDs, fid)
		if st, ok := lb.cachedStates[id]; ok {
			st.ID = fid
			lb.cachedStates[fid] = st
		}
		lb.siblings[fid] = id
		lb.siblings[id] = fid
	}
	return fid, err
}

func (lb *LiveBackend) Try(ctx context.Context, id proofstate.StateID, tactic string, b proofstate.Budget) (proofstate.StepResult, error) {
	if lb.sess == nil || lb.logicalClosed {
		return proofstate.StepResult{}, proofstate.ErrSessionClosed
	}
	res, err := lb.sess.Try(ctx, id, tactic, b)
	if err == nil && res.OK && res.State != nil {
		lb.trackedIDs = append(lb.trackedIDs, res.State.ID)
		lb.cachedStates[res.State.ID] = *res.State
		if lb.faults.SkipSiblingIsolation {
			if sib, ok := lb.siblings[id]; ok {
				lb.corrupted[sib] = true
			}
		}
	}
	return res, err
}

func (lb *LiveBackend) TryMany(ctx context.Context, id proofstate.StateID, tactics []string, b proofstate.Budget) ([]proofstate.StepResult, error) {
	if lb.sess == nil || lb.logicalClosed {
		return nil, proofstate.ErrSessionClosed
	}
	results, err := lb.sess.TryMany(ctx, id, tactics, b)
	if err == nil {
		for _, res := range results {
			if res.OK && res.State != nil {
				lb.trackedIDs = append(lb.trackedIDs, res.State.ID)
				lb.cachedStates[res.State.ID] = *res.State
			}
		}
		if lb.faults.SkipSiblingIsolation {
			if sib, ok := lb.siblings[id]; ok {
				lb.corrupted[sib] = true
			}
		}
	}
	return results, err
}

func (lb *LiveBackend) Restore(ctx context.Context, id proofstate.StateID) (proofstate.State, error) {
	if lb.sess == nil || lb.logicalClosed {
		if lb.faults.AllowStaleRestore {
			if cached, ok := lb.cachedStates[id]; ok {
				return cached, nil
			}
		}
		return proofstate.State{}, proofstate.ErrSessionClosed
	}
	st, err := lb.sess.Restore(ctx, id)
	if err != nil && lb.faults.AllowStaleRestore && isStaleOrClosedErr(err) {
		if cached, ok := lb.cachedStates[id]; ok {
			return cached, nil
		}
	}
	return st, err
}

func (lb *LiveBackend) Release(ctx context.Context, ids ...proofstate.StateID) error {
	if lb.sess == nil || lb.logicalClosed {
		return proofstate.ErrSessionClosed
	}
	return lb.sess.Release(ctx, ids...)
}

func (lb *LiveBackend) CancelProbe(ctx context.Context) (error, proofstate.StepResult, error) {
	if lb.sess == nil || lb.logicalClosed {
		return proofstate.ErrSessionClosed, proofstate.StepResult{}, proofstate.ErrSessionClosed
	}
	st, err := lb.sess.StartGoal(ctx, "slowTree 20 0 = 0")
	if err != nil {
		return err, proofstate.StepResult{}, err
	}
	cancelCtx, cancel := context.WithTimeout(ctx, 25*time.Millisecond)
	defer cancel()
	_, canceledErr := lb.sess.Try(cancelCtx, st.ID, "rfl", proofstate.Budget{MaxHeartbeats: 500_000_000})

	if err := lb.sess.Restart(ctx); err != nil {
		return canceledErr, proofstate.StepResult{}, err
	}
	fresh, err := lb.sess.StartGoal(ctx, "2 + 2 = 4")
	if err != nil {
		return canceledErr, proofstate.StepResult{}, err
	}
	lb.trackedIDs = append(lb.trackedIDs, fresh.ID)
	nextRes, nextErr := lb.sess.Try(ctx, fresh.ID, "rfl", proofstate.Budget{})
	if nextErr == nil && nextRes.OK && nextRes.State != nil {
		lb.trackedIDs = append(lb.trackedIDs, nextRes.State.ID)
		if lb.faults.LeakCancelledResponse {
			nextRes.Tactic = "leaked_slowTree"
		}
	}
	return canceledErr, nextRes, nextErr
}

func (lb *LiveBackend) Edit(_ context.Context, seq int) error {
	demoPath := filepath.Join(lb.root, "Demo.lean")
	orig, err := os.ReadFile(demoPath)
	if err != nil {
		return fmt.Errorf("read Demo.lean: %w", err)
	}
	updated := append(orig, []byte(fmt.Sprintf("\ndef edited_%d : Nat := %d\n", seq, seq))...)
	if err := os.WriteFile(demoPath, updated, 0600); err != nil {
		return fmt.Errorf("write Demo.lean: %w", err)
	}
	return nil
}

func (lb *LiveBackend) Rebuild(ctx context.Context) (proofstate.Binding, error) {
	if _, err := lake.Build(ctx, lb.tc, lb.root, lake.BuildOptions{}, "Demo"); err != nil {
		return proofstate.Binding{}, fmt.Errorf("lake build Demo: %w", err)
	}
	if lb.sess != nil && !lb.logicalClosed {
		if err := lb.sess.Restart(ctx); err != nil {
			return proofstate.Binding{}, err
		}
		return lb.sess.Binding(), nil
	}
	return proofstate.Binding{}, nil
}

func (lb *LiveBackend) Script(id proofstate.StateID) ([]string, error) {
	if lb.sess == nil || lb.logicalClosed {
		return nil, proofstate.ErrSessionClosed
	}
	return lb.sess.Script(id)
}

func (lb *LiveBackend) VerifyReplay(ctx context.Context, id proofstate.StateID) (proofstate.ReplayEvidence, error) {
	if lb.sess == nil || lb.logicalClosed {
		return proofstate.ReplayEvidence{}, proofstate.ErrSessionClosed
	}
	return lb.sess.VerifyReplay(ctx, id, axioms.CoreAxiomPolicy())
}

func (lb *LiveBackend) VerifyIndependent(ctx context.Context, stmt string, script []string) (proofstate.ReplayEvidence, error) {
	return proofstate.VerifyScript(ctx, lb.root, proofstate.OpenOptions{
		Modules:   []string{"Demo"},
		UseCache:  true,
		Toolchain: &lb.tc,
	}, "", stmt, script, axioms.CoreAxiomPolicy())
}

func (lb *LiveBackend) Close() error {
	if lb.reuseSession {
		if lb.sess != nil && len(lb.trackedIDs) > 0 {
			_ = lb.sess.Release(context.Background(), lb.trackedIDs...)
			lb.trackedIDs = lb.trackedIDs[:0]
		}
		lb.logicalClosed = true
		return nil
	}
	if lb.sess == nil {
		return nil
	}
	err := lb.sess.Close()
	lb.logicalClosed = true
	return err
}

// ModelBackend is a fast deterministic in-memory model of proofstate.Session
// for high-iteration Machine.Run exploration and deterministic fault shrinking.
type ModelBackend struct {
	faults FaultConfig

	open      bool
	dirty     bool
	gen       int
	seq       int
	srcRev    int
	buildRev  int
	handles   map[proofstate.StateID]*modelHandle
	retired   map[proofstate.StateID]*modelHandle
	siblings  map[proofstate.StateID]proofstate.StateID
	corrupted map[proofstate.StateID]bool
}

type modelHandle struct {
	stmt     string
	goals    []proofstate.Goal
	complete bool
	hasSorry bool
	script   []string
}

// NewModelBackend returns a fresh deterministic ModelBackend with faults.
func NewModelBackend(faults FaultConfig) *ModelBackend {
	return &ModelBackend{
		faults:    faults,
		handles:   make(map[proofstate.StateID]*modelHandle),
		retired:   make(map[proofstate.StateID]*modelHandle),
		siblings:  make(map[proofstate.StateID]proofstate.StateID),
		corrupted: make(map[proofstate.StateID]bool),
	}
}

func (m *ModelBackend) binding() proofstate.Binding {
	return proofstate.Binding{
		Toolchain:     toolchain.Identity{Release: "v4.37.1"},
		BuildSHA256:   fmt.Sprintf("model-build-%d", m.buildRev),
		SourcesSHA256: fmt.Sprintf("model-src-%d", m.srcRev),
		Modules:       []string{"Demo"},
	}
}

func (m *ModelBackend) nextID() proofstate.StateID {
	m.seq++
	return proofstate.StateID(fmt.Sprintf("ps-model-g%d-h%d", m.gen, m.seq))
}

func (m *ModelBackend) retireAll() {
	for id, h := range m.handles {
		m.retired[id] = h
	}
	clear(m.handles)
}

func (m *ModelBackend) Open(_ context.Context) (proofstate.Binding, error) {
	m.gen++
	m.open = true
	m.dirty = false
	m.retireAll()
	return m.binding(), nil
}

func (m *ModelBackend) CheckFreshness(_ context.Context) error {
	if !m.open {
		return proofstate.ErrSessionClosed
	}
	if m.dirty {
		return proofstate.ErrInputsChanged
	}
	return nil
}

func (m *ModelBackend) StartGoal(_ context.Context, stmt string) (proofstate.State, error) {
	if !m.open {
		return proofstate.State{}, proofstate.ErrSessionClosed
	}
	if m.dirty {
		return proofstate.State{}, proofstate.ErrInputsChanged
	}
	id := m.nextID()
	goals := []proofstate.Goal{{MVarID: "m_" + string(id), Target: stmt}}
	m.handles[id] = &modelHandle{stmt: stmt, goals: goals}
	return proofstate.State{ID: id, Binding: m.binding(), Goals: cloneGoals(goals)}, nil
}

func (m *ModelBackend) lookup(id proofstate.StateID) (*modelHandle, error) {
	if !m.open {
		return nil, proofstate.ErrSessionClosed
	}
	if m.dirty {
		return nil, proofstate.ErrInputsChanged
	}
	if h, ok := m.handles[id]; ok {
		return h, nil
	}
	if _, ok := m.retired[id]; ok {
		return nil, proofstate.ErrStaleState
	}
	return nil, proofstate.ErrInvalidHandle
}

func (m *ModelBackend) Goals(_ context.Context, id proofstate.StateID) (proofstate.State, error) {
	h, err := m.lookup(id)
	if err != nil {
		return proofstate.State{}, err
	}
	gs := cloneGoals(h.goals)
	if m.faults.SkipSiblingIsolation && m.corrupted[id] && len(gs) > 0 {
		gs[0].Target = "False /* corrupted sibling */"
	}
	return proofstate.State{
		ID:       id,
		Binding:  m.binding(),
		Goals:    gs,
		Complete: h.complete,
		HasSorry: h.hasSorry,
	}, nil
}

func (m *ModelBackend) Fork(_ context.Context, id proofstate.StateID) (proofstate.StateID, error) {
	h, err := m.lookup(id)
	if err != nil {
		return "", err
	}
	fid := m.nextID()
	m.handles[fid] = &modelHandle{
		stmt:     h.stmt,
		goals:    cloneGoals(h.goals),
		complete: h.complete,
		hasSorry: h.hasSorry,
		script:   slices.Clone(h.script),
	}
	m.siblings[fid] = id
	m.siblings[id] = fid
	return fid, nil
}

func (m *ModelBackend) stepHandle(id proofstate.StateID, h *modelHandle, tac string) proofstate.StepResult {
	if h.complete {
		return proofstate.StepResult{OK: false, Tactic: tac, Error: "no goals to be solved"}
	}
	if m.faults.SkipSiblingIsolation {
		if sib, ok := m.siblings[id]; ok {
			m.corrupted[sib] = true
		}
	}
	switch {
	case tac == "skip":
		cid := m.nextID()
		ch := &modelHandle{stmt: h.stmt, goals: cloneGoals(h.goals), script: append(slices.Clone(h.script), tac)}
		m.handles[cid] = ch
		st := proofstate.State{ID: cid, Parent: id, Binding: m.binding(), Goals: cloneGoals(ch.goals)}
		return proofstate.StepResult{OK: true, State: &st, Tactic: tac}
	case tac == "sorry":
		cid := m.nextID()
		ch := &modelHandle{stmt: h.stmt, complete: true, hasSorry: true, script: append(slices.Clone(h.script), tac)}
		m.handles[cid] = ch
		st := proofstate.State{ID: cid, Parent: id, Binding: m.binding(), Complete: true, HasSorry: true}
		return proofstate.StepResult{OK: true, State: &st, Tactic: tac, Progress: true}
	case tac == "exact Nat.zero":
		return proofstate.StepResult{OK: false, Tactic: tac, Error: "type mismatch"}
	case tac == "intro a b" && strings.Contains(h.stmt, "a b : Nat") && len(h.goals) == 1 && len(h.goals[0].Hyps) == 0:
		cid := m.nextID()
		goals := []proofstate.Goal{{
			MVarID: "m_" + string(cid),
			Target: "a + b = b + a ∧ a + 0 = a",
			Hyps: []proofstate.Hypothesis{
				{FVarID: "f_a", UserName: "a", Type: "Nat"},
				{FVarID: "f_b", UserName: "b", Type: "Nat"},
			},
		}}
		ch := &modelHandle{stmt: h.stmt, goals: goals, script: append(slices.Clone(h.script), tac)}
		m.handles[cid] = ch
		st := proofstate.State{ID: cid, Parent: id, Binding: m.binding(), Goals: cloneGoals(goals)}
		return proofstate.StepResult{OK: true, State: &st, Tactic: tac, Progress: true}
	case tac == "intro a b; constructor" && strings.Contains(h.stmt, "a b : Nat") && len(h.goals) == 1 && len(h.goals[0].Hyps) == 0:
		cid := m.nextID()
		goals := []proofstate.Goal{
			{MVarID: "m1_" + string(cid), Target: "a + b = b + a"},
			{MVarID: "m2_" + string(cid), Target: "a + 0 = a"},
		}
		ch := &modelHandle{stmt: h.stmt, goals: goals, script: append(slices.Clone(h.script), tac)}
		m.handles[cid] = ch
		st := proofstate.State{ID: cid, Parent: id, Binding: m.binding(), Goals: cloneGoals(goals)}
		return proofstate.StepResult{OK: true, State: &st, Tactic: tac, Progress: true}
	case (tac == "intro a b; omega" && strings.Contains(h.stmt, "a b : Nat") && len(h.goals) == 1 && len(h.goals[0].Hyps) == 0) ||
		(tac == "intro n; rfl" && strings.Contains(h.stmt, "n : Nat") && len(h.goals) == 1) ||
		(tac == "rfl" && h.stmt == "2 + 2 = 4"):
		cid := m.nextID()
		ch := &modelHandle{stmt: h.stmt, complete: true, script: append(slices.Clone(h.script), tac)}
		m.handles[cid] = ch
		st := proofstate.State{ID: cid, Parent: id, Binding: m.binding(), Complete: true}
		return proofstate.StepResult{OK: true, State: &st, Tactic: tac, Progress: true}
	default:
		return proofstate.StepResult{OK: false, Tactic: tac, Error: "tactic not applicable"}
	}
}

func (m *ModelBackend) Try(_ context.Context, id proofstate.StateID, tactic string, _ proofstate.Budget) (proofstate.StepResult, error) {
	h, err := m.lookup(id)
	if err != nil {
		return proofstate.StepResult{}, err
	}
	return m.stepHandle(id, h, tactic), nil
}

func (m *ModelBackend) TryMany(_ context.Context, id proofstate.StateID, tactics []string, _ proofstate.Budget) ([]proofstate.StepResult, error) {
	h, err := m.lookup(id)
	if err != nil {
		return nil, err
	}
	out := make([]proofstate.StepResult, len(tactics))
	for i, tac := range tactics {
		out[i] = m.stepHandle(id, h, tac)
	}
	return out, nil
}

func (m *ModelBackend) Restore(_ context.Context, id proofstate.StateID) (proofstate.State, error) {
	h, err := m.lookup(id)
	if err != nil {
		if m.faults.AllowStaleRestore {
			if rh, ok := m.retired[id]; ok {
				return proofstate.State{
					ID:       id,
					Binding:  m.binding(),
					Goals:    cloneGoals(rh.goals),
					Complete: rh.complete,
					HasSorry: rh.hasSorry,
				}, nil
			}
		}
		return proofstate.State{}, err
	}
	return proofstate.State{
		ID:       id,
		Binding:  m.binding(),
		Goals:    cloneGoals(h.goals),
		Complete: h.complete,
		HasSorry: h.hasSorry,
	}, nil
}

func (m *ModelBackend) Release(_ context.Context, ids ...proofstate.StateID) error {
	if !m.open {
		return proofstate.ErrSessionClosed
	}
	for _, id := range ids {
		if h, ok := m.handles[id]; ok {
			m.retired[id] = h
			delete(m.handles, id)
		}
	}
	return nil
}

func (m *ModelBackend) CancelProbe(_ context.Context) (error, proofstate.StepResult, error) {
	if !m.open {
		return proofstate.ErrSessionClosed, proofstate.StepResult{}, proofstate.ErrSessionClosed
	}
	m.retireAll()
	m.gen++
	cid := m.nextID()
	ch := &modelHandle{stmt: "2 + 2 = 4", complete: true, script: []string{"rfl"}}
	m.handles[cid] = ch
	st := proofstate.State{ID: cid, Binding: m.binding(), Complete: true}
	tac := "rfl"
	if m.faults.LeakCancelledResponse {
		tac = "leaked_slowTree"
	}
	return context.DeadlineExceeded, proofstate.StepResult{OK: true, State: &st, Tactic: tac, Progress: true}, nil
}

func (m *ModelBackend) Edit(_ context.Context, _ int) error {
	m.srcRev++
	m.dirty = true
	m.retireAll()
	return nil
}

func (m *ModelBackend) Rebuild(_ context.Context) (proofstate.Binding, error) {
	m.buildRev = m.srcRev
	m.dirty = false
	m.retireAll()
	m.gen++
	return m.binding(), nil
}

func (m *ModelBackend) Script(id proofstate.StateID) ([]string, error) {
	h, err := m.lookup(id)
	if err != nil {
		return nil, err
	}
	return slices.Clone(h.script), nil
}

func (m *ModelBackend) VerifyReplay(_ context.Context, id proofstate.StateID) (proofstate.ReplayEvidence, error) {
	h, err := m.lookup(id)
	if err != nil {
		return proofstate.ReplayEvidence{}, err
	}
	if !h.complete {
		return proofstate.ReplayEvidence{}, proofstate.ErrNotComplete
	}
	if h.hasSorry {
		return proofstate.ReplayEvidence{}, proofstate.ErrHasSorry
	}
	return proofstate.ReplayEvidence{
		Verified:       true,
		FreshProcessOK: true,
		KernelStatus:   "proved",
		StatementID:    "stmt:" + h.stmt,
		BodyID:         "body:" + strings.Join(h.script, ";"),
	}, nil
}

func (m *ModelBackend) VerifyIndependent(_ context.Context, stmt string, script []string) (proofstate.ReplayEvidence, error) {
	return proofstate.ReplayEvidence{
		Verified:       true,
		FreshProcessOK: true,
		KernelStatus:   "proved",
		StatementID:    "stmt:" + stmt,
		BodyID:         "body:" + strings.Join(script, ";"),
	}, nil
}

func (m *ModelBackend) Close() error {
	m.open = false
	m.retireAll()
	return nil
}
