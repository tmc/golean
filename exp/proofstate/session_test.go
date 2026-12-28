package proofstate

import (
	"errors"
	"slices"
	"testing"
)

// Exercise the Go side of fork and rollback without launching Lean.
func TestSiblingScripts(t *testing.T) {
	s := &Session{handles: make(map[StateID]*handleMeta)}
	id := s.newStateIDLocked()
	parent := &handleMeta{statementID: "original", script: []string{"intro h"}}
	s.handles[id] = parent
	failed := s.materializeStepLocked(id, parent, workerStepResp{Error: "failed"})
	if failed.State != nil || len(s.handles) != 1 {
		t.Fatal("failed tactic left a checkpoint")
	}
	var children []StateID
	for _, tactic := range []string{"exact h", "assumption"} {
		step := s.materializeStepLocked(id, parent, workerStepResp{OK: true, Complete: true, Tactic: tactic})
		child := step.State.ID
		if s.handles[child].statementID != parent.statementID || step.State.Parent != id {
			t.Fatal("checkpoint lost its parent or statement")
		}
		children = append(children, child)
	}
	delete(s.handles, id)
	for i, tactic := range []string{"exact h", "assumption"} {
		script, err := s.Script(children[i])
		if err != nil || !slices.Equal(script, []string{"intro h", tactic}) {
			t.Fatalf("script = %q, %v", script, err)
		}
		script[0] = "changed"
		again, err := s.Script(children[i])
		if err != nil || again[0] != "intro h" {
			t.Fatalf("script changed through caller slice: %q, %v", again, err)
		}
	}
	s.workerDead = true
	if _, err := s.Script(children[0]); !errors.Is(err, ErrStaleState) {
		t.Fatalf("script after worker exit: %v", err)
	}
}
