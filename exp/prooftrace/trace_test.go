package prooftrace_test

import (
	"bytes"
	"errors"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
	"time"

	"github.com/tmc/golean/exp/challenge"
	"github.com/tmc/golean/exp/internal/axioms"
	"github.com/tmc/golean/exp/proofstate"
	"github.com/tmc/golean/exp/prooftrace"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

func TestClassifyStep(t *testing.T) {
	closedState := &proofstate.State{ID: "s1", Complete: true, HasSorry: false}
	sorryState := &proofstate.State{ID: "s2", Complete: true, HasSorry: true}
	openState := &proofstate.State{ID: "s3", Complete: false, HasSorry: false, Goals: []proofstate.Goal{{Target: "a = a"}}}

	tests := []struct {
		name string
		res  proofstate.StepResult
		want prooftrace.Outcome
	}{
		{
			name: "closed",
			res:  proofstate.StepResult{OK: true, Progress: true, State: closedState},
			want: prooftrace.OutcomeClosed,
		},
		{
			name: "progress",
			res:  proofstate.StepResult{OK: true, Progress: true, State: openState},
			want: prooftrace.OutcomeProgress,
		},
		{
			name: "no_progress",
			res:  proofstate.StepResult{OK: true, Progress: false, State: openState},
			want: prooftrace.OutcomeNoProgress,
		},
		{
			name: "failed",
			res:  proofstate.StepResult{OK: false, Error: "tactic failed"},
			want: prooftrace.OutcomeFailed,
		},
		{
			name: "budget_exceeded",
			res:  proofstate.StepResult{OK: false, BudgetExceeded: true, Error: "deterministic timeout"},
			want: prooftrace.OutcomeBudgetExceeded,
		},
		{
			name: "sorry_rejected",
			res:  proofstate.StepResult{OK: true, Progress: true, State: sorryState},
			want: prooftrace.OutcomeSorryRejected,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			if got := prooftrace.ClassifyStep(tc.res); got != tc.want {
				t.Fatalf("ClassifyStep() = %q, want %q", got, tc.want)
			}
		})
	}
}

func TestJSONAndJSONLRoundTrip(t *testing.T) {
	tape := challenge.NewTapeLink([]byte{1, 2, 3, 4}, []byte{1, 2}, "tok-1", "corpus/t1", "rev1", 42)
	tr := prooftrace.Trace{
		ID: "trace-add-comm",
		Binding: proofstate.Binding{
			Toolchain:     toolchain.Identity{Release: "v4.37.1", Revision: "abc123", Digest: strings.Repeat("a", 64)},
			BuildSHA256:   strings.Repeat("b", 64),
			SourcesSHA256: strings.Repeat("c", 64),
			Modules:       []string{"Helpers"},
			Options:       map[string]string{"pp.all": "false"},
		},
		Module:              "Helpers",
		Statement:           "∀ (a b : Nat), a + b = b + a",
		Goal:                "∀ (a b : Nat), a + b = b + a",
		ExpectedStatementID: strings.Repeat("d", 64),
		Steps: []prooftrace.Attempt{
			{
				Seq:         1,
				Parent:      "ps-1",
				Candidate:   "distractor",
				Module:      "Helpers",
				Tactic:      "exact distractor",
				OK:          false,
				Outcome:     prooftrace.OutcomeFailed,
				GoalsBefore: 1,
				GoalsAfter:  1,
				Heartbeats:  1200,
				ElapsedNS:   450000,
				Error:       "type mismatch",
			},
			{
				Seq:            2,
				Parent:         "ps-1",
				Result:         "ps-2",
				Candidate:      "step_lemma",
				Module:         "Helpers",
				Tactic:         "apply step_lemma",
				OK:             true,
				Outcome:        prooftrace.OutcomeProgress,
				Progress:       true,
				Complete:       false,
				GoalsBefore:    1,
				GoalsAfter:     1,
				RemainingGoals: []string{"a + 0 = a"},
				Heartbeats:     2300,
				ElapsedNS:      610000,
			},
			{
				Seq:         3,
				Parent:      "ps-1",
				Result:      "ps-3",
				Candidate:   "add_comm_wrap",
				Module:      "Helpers",
				Tactic:      "exact add_comm_wrap",
				OK:          true,
				Outcome:     prooftrace.OutcomeClosed,
				Progress:    true,
				Complete:    true,
				GoalsBefore: 1,
				GoalsAfter:  0,
				Heartbeats:  1900,
				ElapsedNS:   510000,
			},
		},
		FinalScript: []string{"exact add_comm_wrap"},
		Evidence: &proofstate.ReplayEvidence{
			Verified:       true,
			FreshProcessOK: true,
			KernelStatus:   "proved",
			StatementID:    strings.Repeat("d", 64),
			BodyID:         strings.Repeat("e", 64),
			Axioms:         []string{},
			Script:         "import Helpers\ntheorem _golean_replay : ∀ (a b : Nat), a + b = b + a := by\n  exact add_comm_wrap\n",
			Elapsed:        150 * time.Millisecond,
		},
		Tape:          tape,
		ScoreVerified: true,
		Notes:         []string{"verified via fresh Lean process and synthesis.Checker"},
	}

	var buf1, buf2 bytes.Buffer
	if err := prooftrace.WriteJSON(&buf1, tr); err != nil {
		t.Fatalf("WriteJSON #1: %v", err)
	}
	if err := prooftrace.WriteJSON(&buf2, tr); err != nil {
		t.Fatalf("WriteJSON #2: %v", err)
	}
	if !bytes.Equal(buf1.Bytes(), buf2.Bytes()) {
		t.Fatalf("WriteJSON not deterministic:\n%s\nvs\n%s", buf1.String(), buf2.String())
	}

	got, err := prooftrace.ReadJSON(bytes.NewReader(buf1.Bytes()))
	if err != nil {
		t.Fatalf("ReadJSON: %v", err)
	}
	want := tr
	want.Schema = prooftrace.Schema
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("ReadJSON mismatch:\ngot:  %+v\nwant: %+v", got, want)
	}

	// JSONL round-trip with multiple traces (one verified, one failed).
	failedTrace := prooftrace.Trace{
		Schema: prooftrace.Schema,
		ID:     "trace-failed",
		Steps: []prooftrace.Attempt{
			{
				Seq:         1,
				Tactic:      "sorry",
				OK:          true,
				Outcome:     prooftrace.OutcomeSorryRejected,
				Complete:    true,
				HasSorry:    true,
				GoalsBefore: 1,
				GoalsAfter:  0,
			},
		},
		ScoreVerified: false,
	}
	var jsonlBuf bytes.Buffer
	if err := prooftrace.WriteJSONL(&jsonlBuf, []prooftrace.Trace{tr, failedTrace}); err != nil {
		t.Fatalf("WriteJSONL: %v", err)
	}
	if lines := strings.Count(jsonlBuf.String(), "\n"); lines != 2 {
		t.Fatalf("expected 2 JSONL lines, got %d", lines)
	}
	gotList, err := prooftrace.ReadJSONL(bytes.NewReader(jsonlBuf.Bytes()))
	if err != nil {
		t.Fatalf("ReadJSONL: %v", err)
	}
	if len(gotList) != 2 {
		t.Fatalf("ReadJSONL returned %d traces, want 2", len(gotList))
	}
	if !reflect.DeepEqual(gotList[0], want) {
		t.Fatalf("JSONL[0] mismatch:\ngot:  %+v\nwant: %+v", gotList[0], want)
	}
	if !reflect.DeepEqual(gotList[1], failedTrace) {
		t.Fatalf("JSONL[1] mismatch:\ngot:  %+v\nwant: %+v", gotList[1], failedTrace)
	}
}

func TestReadJSONValidationRejectsMalformed(t *testing.T) {
	tests := []struct {
		name    string
		input   string
		wantErr error
	}{
		{
			name:    "wrong_schema",
			input:   `{"schema":"other/v0","steps":[]}`,
			wantErr: prooftrace.ErrInvalidSchema,
		},
		{
			name:  "unknown_field",
			input: `{"schema":"golean.prooftrace/v1","steps":[],"extra":1}`,
		},
		{
			name:  "invalid_outcome",
			input: `{"schema":"golean.prooftrace/v1","steps":[{"seq":1,"tactic":"rfl","outcome":"bogus"}]}`,
		},
		{
			name:  "trailing_data",
			input: `{"schema":"golean.prooftrace/v1","steps":[]}{"extra":true}`,
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			_, err := prooftrace.ReadJSON(strings.NewReader(tc.input))
			if err == nil {
				t.Fatalf("ReadJSON(%s) succeeded, want error", tc.name)
			}
			if tc.wantErr != nil && !errors.Is(err, tc.wantErr) {
				t.Fatalf("error = %v, want %v", err, tc.wantErr)
			}
		})
	}
}

func TestCheckEvidence(t *testing.T) {
	baseEv := proofstate.ReplayEvidence{
		Verified:       true,
		FreshProcessOK: true,
		KernelStatus:   "proved",
		StatementID:    "stmt-id-1",
		Axioms:         []string{"propext"},
	}
	policy := axioms.CoreAxiomPolicy()

	if violations, err := prooftrace.CheckEvidence(baseEv, "stmt-id-1", policy); err != nil || len(violations) != 0 {
		t.Fatalf("clean evidence rejected: violations=%v err=%v", violations, err)
	}

	missing := baseEv
	missing.StatementID = ""
	if _, err := prooftrace.CheckEvidence(missing, "", policy); !errors.Is(err, prooftrace.ErrStatementMismatch) {
		t.Fatalf("missing identity error = %v, want ErrStatementMismatch", err)
	}

	// Tampered statement identity must fail.
	if _, err := prooftrace.CheckEvidence(baseEv, "stmt-id-other", policy); !errors.Is(err, prooftrace.ErrStatementMismatch) {
		t.Fatalf("statement mismatch error = %v, want ErrStatementMismatch", err)
	}

	// Disallowed custom axiom must fail.
	customEv := baseEv
	customEv.Axioms = []string{"propext", "tainted_ax"}
	violations, err := prooftrace.CheckEvidence(customEv, "stmt-id-1", policy)
	if !errors.Is(err, prooftrace.ErrPolicyViolation) {
		t.Fatalf("custom axiom error = %v, want ErrPolicyViolation", err)
	}
	if len(violations) != 1 || violations[0] != "tainted_ax" {
		t.Fatalf("violations = %v, want [tainted_ax]", violations)
	}

	// sorryAx must fail even if policy allows custom axioms.
	sorryEv := baseEv
	sorryEv.Axioms = []string{"sorryAx"}
	if _, err := prooftrace.CheckEvidence(sorryEv, "stmt-id-1", axioms.AxiomPolicy{AllowCore: true, AllowCustom: []string{"sorryAx"}}); !errors.Is(err, prooftrace.ErrHasSorry) {
		t.Fatalf("sorryAx error = %v, want ErrHasSorry", err)
	}

	// Unverified fresh process must fail.
	noFresh := baseEv
	noFresh.FreshProcessOK = false
	if _, err := prooftrace.CheckEvidence(noFresh, "stmt-id-1", policy); !errors.Is(err, prooftrace.ErrReplayUnverified) {
		t.Fatalf("noFresh error = %v, want ErrReplayUnverified", err)
	}
}

func TestLiveReplayVerificationAndRejections(t *testing.T) {
	if os.Getenv("GOLEAN_TEST_RELEASE") != "v4.37.1" {
		t.Skip("set GOLEAN_TEST_RELEASE=v4.37.1")
	}

	ctx := t.Context()
	root := t.TempDir()
	files := map[string]string{
		"lean-toolchain": "leanprover/lean4:v4.37.1\n",
		"lakefile.toml":  "name = \"tracedemo\"\n[[lean_lib]]\nname = \"TraceLib\"\n",
		"TraceLib.lean": `axiom custom_bad_ax : ∀ (a b : Nat), a + b = b + a
theorem clean_comm (a b : Nat) : a + b = b + a := Nat.add_comm a b
theorem tainted_comm (a b : Nat) : a + b = b + a := custom_bad_ax a b
`,
	}
	for name, content := range files {
		if err := os.WriteFile(filepath.Join(root, name), []byte(content), 0600); err != nil {
			t.Fatalf("write %s: %v", name, err)
		}
	}

	tc, err := toolchain.Subprocess(ctx, root)
	if err != nil {
		t.Fatalf("Lean v4.37.1 not available: %v", err)
	}
	if res, err := lake.Build(ctx, tc, root, lake.BuildOptions{}, "TraceLib"); err != nil {
		t.Fatalf("lake build: %v %+v", err, res)
	}

	opts := proofstate.OpenOptions{
		Modules:   []string{"TraceLib"},
		UseCache:  true,
		Toolchain: &tc,
	}
	policy := axioms.CoreAxiomPolicy()

	// 1. Clean replay succeeds and yields a StatementID.
	cleanTrace := prooftrace.Trace{
		Schema:      prooftrace.Schema,
		ID:          "live-clean",
		Module:      "TraceLib",
		Statement:   "∀ (a b : Nat), a + b = b + a",
		FinalScript: []string{"exact clean_comm"},
	}
	ev, err := prooftrace.Replay(ctx, root, opts, cleanTrace, policy)
	if err != nil {
		t.Fatalf("Replay(clean) failed: %v", err)
	}
	if !ev.Verified || !ev.FreshProcessOK || ev.KernelStatus != "proved" || ev.StatementID == "" {
		t.Fatalf("unexpected clean evidence: %+v", ev)
	}

	// 2. Exact matching ExpectedStatementID passes.
	cleanTrace.ExpectedStatementID = ev.StatementID
	ev2, err := prooftrace.Replay(ctx, root, opts, cleanTrace, policy)
	if err != nil || !ev2.Verified || ev2.StatementID != ev.StatementID {
		t.Fatalf("Replay(matching StatementID) failed: ev=%+v err=%v", ev2, err)
	}

	// 3. Tampered ExpectedStatementID is rejected.
	tampered := cleanTrace
	tampered.ExpectedStatementID = strings.Repeat("0", 64)
	tamperedEv, err := prooftrace.Replay(ctx, root, opts, tampered, policy)
	if !errors.Is(err, prooftrace.ErrStatementMismatch) {
		t.Fatalf("Replay(tampered StatementID) err = %v, want ErrStatementMismatch", err)
	}
	if tamperedEv.Verified {
		t.Fatalf("tampered replay must not be Verified")
	}

	// 4. Disallowed custom axiom is rejected under CoreAxiomPolicy.
	taintedTrace := prooftrace.Trace{
		Schema:              prooftrace.Schema,
		ID:                  "live-tainted",
		Module:              "TraceLib",
		Statement:           "∀ (a b : Nat), a + b = b + a",
		ExpectedStatementID: ev.StatementID,
		FinalScript:         []string{"exact tainted_comm"},
	}
	taintedEv, err := prooftrace.Replay(ctx, root, opts, taintedTrace, policy)
	if !errors.Is(err, prooftrace.ErrPolicyViolation) {
		t.Fatalf("Replay(tainted) err = %v, want ErrPolicyViolation", err)
	}
	if taintedEv.Verified {
		t.Fatalf("tainted replay must not be Verified")
	}

	// 5. Sorry script is rejected.
	sorryTrace := prooftrace.Trace{
		Schema:      prooftrace.Schema,
		ID:          "live-sorry",
		Module:      "TraceLib",
		Statement:   "∀ (a b : Nat), a + b = b + a",
		FinalScript: []string{"sorry"},
	}
	sorryEv, err := prooftrace.Replay(ctx, root, opts, sorryTrace, policy)
	if !errors.Is(err, prooftrace.ErrHasSorry) {
		t.Fatalf("Replay(sorry) err = %v, want ErrHasSorry", err)
	}
	if sorryEv.Verified {
		t.Fatalf("sorry replay must not be Verified")
	}

	// 6. Empty script is rejected before spawning Lean.
	emptyTrace := prooftrace.Trace{
		Schema:    prooftrace.Schema,
		ID:        "live-empty",
		Statement: "True",
	}
	if _, err := prooftrace.Replay(ctx, root, opts, emptyTrace, policy); !errors.Is(err, prooftrace.ErrEmptyScript) {
		t.Fatalf("Replay(empty) err = %v, want ErrEmptyScript", err)
	}
}
