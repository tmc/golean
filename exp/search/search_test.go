package search_test

import (
	"bytes"
	"encoding/json"
	"errors"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/tmc/golean/exp/internal/axioms"
	"github.com/tmc/golean/exp/internal/leanindex"
	"github.com/tmc/golean/exp/proofstate"
	"github.com/tmc/golean/exp/prooftrace"
	"github.com/tmc/golean/exp/search"
	"github.com/tmc/golean/exp/synthesis"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

func TestParseTypeShape(t *testing.T) {
	tests := []struct {
		name       string
		typeText   string
		resultHead string
		headConst  string
		arity      int
		argHeads   []string
		wantConsts []string
	}{
		{
			name:       "nat_add_comm",
			typeText:   "∀ (a b : Nat), a + b = b + a",
			resultHead: "Eq",
			headConst:  "HAdd.hAdd",
			arity:      2,
			argHeads:   []string{"Nat", "Nat"},
			wantConsts: []string{"Eq", "HAdd.hAdd", "Nat"},
		},
		{
			name:       "nat_mul_zero",
			typeText:   "∀ (a : Nat), a * 0 = 0",
			resultHead: "Eq",
			headConst:  "HMul.hMul",
			arity:      1,
			argHeads:   []string{"Nat"},
			wantConsts: []string{"Eq", "HMul.hMul", "Nat"},
		},
		{
			name:       "implication_step_lemma",
			typeText:   "∀ (a b : Nat), a + 0 = a → a + b = b + a",
			resultHead: "Eq",
			headConst:  "HAdd.hAdd",
			arity:      3,
			argHeads:   []string{"Nat", "Nat", "Eq"},
			wantConsts: []string{"Eq", "HAdd.hAdd", "Nat"},
		},
		{
			name:       "bitvec_dependent_arrow",
			typeText:   "(n : Nat) → BitVec n → BitVec n → BitVec n",
			resultHead: "BitVec",
			headConst:  "BitVec",
			arity:      3,
			argHeads:   []string{"Nat", "BitVec", "BitVec"},
			wantConsts: []string{"BitVec", "Nat"},
		},
		{
			name:       "conjunction_lower_precedence_than_eq",
			typeText:   "∀ (a b : Nat), Nat.add a b = Nat.add b a ∧ a ≤ b",
			resultHead: "And",
			headConst:  "And",
			arity:      2,
			argHeads:   []string{"Nat", "Nat"},
			wantConsts: []string{"And", "Eq", "LE.le", "Nat", "Nat.add"},
		},
		{
			name:       "explicit_eq_prefix",
			typeText:   "@Eq Nat (Nat.add a b) (Nat.add b a)",
			resultHead: "Eq",
			headConst:  "Nat.add",
			arity:      0,
			wantConsts: []string{"Eq", "Nat", "Nat.add"},
		},
		{
			name:       "implicit_and_instance_binders",
			typeText:   "∀ {α : Type u} [Add α] (x y : α), x + y = y + x",
			resultHead: "Eq",
			headConst:  "HAdd.hAdd",
			arity:      4,
			argHeads:   []string{"Add"},
			wantConsts: []string{"Add", "Eq", "HAdd.hAdd"},
		},
	}

	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got := search.ParseTypeShape(tc.typeText)
			if got.ResultHead != tc.resultHead {
				t.Errorf("ResultHead = %q, want %q", got.ResultHead, tc.resultHead)
			}
			if got.HeadConst != tc.headConst {
				t.Errorf("HeadConst = %q, want %q", got.HeadConst, tc.headConst)
			}
			if got.Arity != tc.arity {
				t.Errorf("Arity = %d, want %d", got.Arity, tc.arity)
			}
			if !slices.Equal(got.ArgHeads, tc.argHeads) {
				t.Errorf("ArgHeads = %v, want %v", got.ArgHeads, tc.argHeads)
			}
			for _, c := range tc.wantConsts {
				if !slices.Contains(got.TypeConsts, c) {
					t.Errorf("TypeConsts = %v missing %q", got.TypeConsts, c)
				}
			}
		})
	}
}

func TestBuildWithSynthesisEnrichmentAndExclusions(t *testing.T) {
	// Build a synthesis.Expr for: ∀ (a b : Nat), Eq Nat (Nat.add a b) (Nat.add b a)
	natExpr := synthesis.Expr{
		/* 0 */ {Kind: "const", Name: []synthesis.Component{{Text: "Nat"}}},
		/* 1 */ {Kind: "const", Name: []synthesis.Component{{Text: "Eq"}}, Levels: []synthesis.Level{{Kind: "succ", Args: []synthesis.Level{{Kind: "zero"}}}}},
		/* 2 */ {Kind: "app", Args: []int{1, 0}},
		/* 3 */ {Kind: "const", Name: []synthesis.Component{{Text: "Nat"}, {Text: "add"}}},
		/* 4 */ {Kind: "bvar", Index: 1},
		/* 5 */ {Kind: "bvar", Index: 0},
		/* 6 */ {Kind: "app", Args: []int{3, 4}},
		/* 7 */ {Kind: "app", Args: []int{6, 5}},
		/* 8 */ {Kind: "app", Args: []int{3, 5}},
		/* 9 */ {Kind: "app", Args: []int{8, 4}},
		/* 10 */ {Kind: "app", Args: []int{2, 7}},
		/* 11 */ {Kind: "app", Args: []int{10, 9}},
		/* 12 */ {Kind: "forall", Binder: "default", Args: []int{0, 11}},
		/* 13 */ {Kind: "forall", Binder: "default", Args: []int{0, 12}},
	}

	shape := search.ParseExprShape(natExpr)
	if shape.ResultHead != "Eq" || shape.HeadConst != "Nat.add" || shape.Arity != 2 || !slices.Equal(shape.ArgHeads, []string{"Nat", "Nat"}) {
		t.Fatalf("ParseExprShape mismatch: %+v", shape)
	}

	lidx := &leanindex.Index{
		Modules: []string{"Base", "Mid", "Unimported"},
		Declarations: map[string]leanindex.Record{
			"base_helper": {
				Module:   "Base",
				Kind:     "theorem",
				Type:     "∀ (a : Nat), a * 0 = 0",
				Axioms:   []string{},
				TypeUses: []string{"Eq", "HMul.hMul", "Nat"},
			},
			"mid_comm": {
				Module:   "Mid",
				Kind:     "theorem",
				Type:     "∀ (a b : Nat), a + b = b + a",
				Axioms:   []string{},
				TypeUses: []string{"Eq", "Nat"},
				BodyUses: []string{"base_helper"}, // creates Mid -> Base module dependency
			},
			"tainted_comm": {
				Module:   "Mid",
				Kind:     "theorem",
				Type:     "∀ (a b : Nat), a + b = b + a",
				Axioms:   []string{"custom_bad_ax"},
				TypeUses: []string{"Eq", "HAdd.hAdd", "Nat"},
			},
			"unimported_comm": {
				Module:   "Unimported",
				Kind:     "theorem",
				Type:     "∀ (a b : Nat), a + b = b + a",
				Axioms:   []string{},
				TypeUses: []string{"Eq", "HAdd.hAdd", "Nat"},
			},
		},
	}

	corpus := []synthesis.Record{
		{
			Module:    "Mid",
			Name:      "mid_comm",
			Kind:      "theorem",
			Statement: natExpr,
		},
	}

	idx := search.Build(lidx, corpus)

	// Verify AST enrichment updated mid_comm HeadConst to Nat.add.
	entry, ok := idx.Lookup("mid_comm")
	if !ok {
		t.Fatalf("mid_comm not found")
	}
	if entry.HeadConst != "Nat.add" || !slices.Contains(entry.TypeConsts, "Nat.add") {
		t.Fatalf("expected AST enrichment on mid_comm, got %+v", entry)
	}

	// Verify target exclusion sets IsTargetExcluded and prevents answer leakage.
	filtered := idx.ExcludeTargets("mid_comm")
	exEntry, _ := filtered.Lookup("mid_comm")
	if !exEntry.IsTargetExcluded {
		t.Fatalf("expected mid_comm.IsTargetExcluded == true")
	}
	hits := filtered.Search(search.Query{
		GoalTarget:      "∀ (a b : Nat), a + b = b + a",
		ExcludeAxioms:   []string{"custom_bad_ax"},
		ImportedModules: []string{"Mid"},
		Mode:            search.ModeStructural,
	})
	for _, h := range hits {
		if h.Name == "mid_comm" {
			t.Fatalf("target-excluded mid_comm leaked into search results")
		}
		if h.Name == "tainted_comm" {
			t.Fatalf("axiom-excluded tainted_comm leaked into search results")
		}
		if h.Name == "unimported_comm" {
			if !h.MissingImport || !strings.Contains(h.ImportNote, "import Unimported") {
				t.Fatalf("expected MissingImport explanation for unimported_comm, got %+v", h)
			}
		}
		if h.Name == "base_helper" && h.MissingImport {
			t.Fatalf("transitive dependency Base of Mid should not be flagged MissingImport")
		}
	}
}

func TestModeNameVsStructuralAndDeterministicTies(t *testing.T) {
	lidx := &leanindex.Index{
		Modules: []string{"M"},
		Declarations: map[string]leanindex.Record{
			"alpha_opaque": {
				Module:   "M",
				Kind:     "theorem",
				Type:     "∀ (a b : Nat), a + b = b + a",
				Axioms:   []string{},
				TypeUses: []string{"Eq", "HAdd.hAdd", "Nat"},
			},
			"nat_distractor_b": {
				Module:   "M",
				Kind:     "theorem",
				Type:     "∀ (n : Nat), n = n",
				Axioms:   []string{},
				TypeUses: []string{"Eq", "Nat"},
			},
			"nat_distractor_a": {
				Module:   "M",
				Kind:     "theorem",
				Type:     "∀ (n : Nat), n = n",
				Axioms:   []string{},
				TypeUses: []string{"Eq", "Nat"},
			},
		},
	}

	idx := search.Build(lidx, nil)
	q := search.Query{
		GoalTarget: "∀ (a b : Nat), a + b = b + a",
		Mode:       search.ModeName,
	}
	nameHits := idx.Search(q)
	if len(nameHits) < 2 || nameHits[0].Name != "nat_distractor_a" || nameHits[1].Name != "nat_distractor_b" {
		t.Fatalf("expected deterministic tie-breaking [nat_distractor_a, nat_distractor_b] in ModeName, got %+v", nameHits)
	}

	q.Mode = search.ModeStructural
	structHits := idx.Search(q)
	if len(structHits) == 0 || structHits[0].Name != "alpha_opaque" {
		t.Fatalf("expected alpha_opaque ranked #1 in ModeStructural, got %+v", structHits)
	}
}

func TestLiveSearchVerifyAndReplay(t *testing.T) {
	if os.Getenv("GOLEAN_TEST_RELEASE") != "v4.37.1" {
		t.Skip("set GOLEAN_TEST_RELEASE=v4.37.1")
	}

	ctx := t.Context()
	root := t.TempDir()
	files := map[string]string{
		"lean-toolchain": "leanprover/lean4:v4.37.1\n",
		"lakefile.toml":  "name = \"searchdemo\"\n[[lean_lib]]\nname = \"Helpers\"\n[[lean_lib]]\nname = \"Extra\"\n",
		"Helpers.lean": `axiom tainted_ax : ∀ (a b : Nat), a + b = b + a

theorem a_add_refl (a b : Nat) : a + b = a + b := rfl
theorem a_mul_refl (a : Nat) : 0 * a = 0 * a := rfl
theorem add_comm_wrap (a b : Nat) : a + b = b + a := Nat.add_comm a b
theorem mul_zero_wrap (a : Nat) : 0 * a = 0 := Nat.zero_mul a
theorem step_lemma (a b : Nat) : a + 0 = a → a + b = b + a := fun _ => Nat.add_comm a b
theorem sub_self_wrap (a : Nat) : a - a = 0 := Nat.sub_self a
theorem bitvec_zero_add (x : BitVec 8) : x + 0#8 = x := BitVec.add_zero x
theorem and_comm_wrap (p q : Prop) : p ∧ q → q ∧ p := fun h => ⟨h.2, h.1⟩
theorem tainted_comm (a b : Nat) : a + b = b + a := tainted_ax a b

theorem nat_distractor_01 (n : Nat) : n = n := rfl
theorem nat_distractor_02 (n : Nat) : True := trivial
theorem nat_distractor_03 (n : Nat) : n ≤ n := Nat.le_refl n
theorem nat_distractor_04 (n m : Nat) : n = n ∧ m = m := ⟨rfl, rfl⟩
theorem nat_distractor_05 (b : Bool) : b = b := rfl
theorem nat_distractor_06 (a : Nat) : a < a + 1 := Nat.lt_succ_self a
theorem prop_distractor_01 (p : Prop) : p → p := fun h => h
theorem bitvec_distractor_01 (x : BitVec 8) : x = x := rfl
`,
		"Extra.lean": `theorem extra_zero_add (a : Nat) : 0 + a = a := Nat.zero_add a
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
	if res, err := lake.Build(ctx, tc, root, lake.BuildOptions{}, "Helpers", "Extra"); err != nil {
		t.Fatalf("lake build: %v %+v", err, res)
	}

	// Capture real leanindex.Index and synthesis.Record corpus.
	lidx, err := leanindex.Capture(ctx, root, []string{"Helpers", "Extra"})
	if err != nil {
		t.Fatalf("leanindex.Capture: %v", err)
	}

	var corpusBuf bytes.Buffer
	if err := synthesis.Export(ctx, root, synthesis.Options{Modules: []string{"Helpers", "Extra"}, TypesOnly: true}, &corpusBuf); err != nil {
		t.Fatalf("synthesis.Export: %v", err)
	}
	var records []synthesis.Record
	dec := json.NewDecoder(&corpusBuf)
	for {
		var r synthesis.Record
		if err := dec.Decode(&r); errors.Is(err, io.EOF) {
			break
		} else if err != nil {
			t.Fatalf("decode synthesis record: %v", err)
		}
		records = append(records, r)
	}
	if len(records) == 0 {
		t.Fatalf("expected exported synthesis records")
	}

	sidx := search.Build(lidx, records)

	// Verify missing-import explanation for Extra.extra_zero_add when only Helpers is imported.
	extraHits := sidx.Search(search.Query{
		GoalTarget:      "∀ (a : Nat), 0 + a = a",
		ImportedModules: []string{"Helpers"},
		Mode:            search.ModeStructural,
	})
	foundExtra := false
	for _, h := range extraHits {
		if h.Name == "extra_zero_add" {
			foundExtra = true
			if !h.MissingImport || !strings.Contains(h.ImportNote, "import Extra") {
				t.Fatalf("expected MissingImport for extra_zero_add, got %+v", h)
			}
		}
	}
	if !foundExtra {
		t.Fatalf("extra_zero_add missing from search hits: %+v", extraHits)
	}

	// Open proofstate.Session with a tight MaxStates cap (16) to prove zero
	// handle leaks across many disposable-fork candidate trials.
	openOpts := proofstate.OpenOptions{
		Modules:   []string{"Helpers"},
		UseCache:  true,
		Toolchain: &tc,
		Budget: proofstate.Budget{
			MaxStates: 16,
		},
	}
	sess, err := proofstate.Open(ctx, root, openOpts)
	if err != nil {
		t.Fatalf("proofstate.Open: %v", err)
	}
	defer sess.Close()

	// 1. VerifyCandidates on a real goal: put tainted_comm FIRST to confirm
	// independent policy verification rejects it and continues to clean add_comm_wrap.
	const commStmt = "∀ (a b : Nat), a + b = b + a"
	st, err := sess.StartGoal(ctx, commStmt)
	if err != nil {
		t.Fatalf("StartGoal: %v", err)
	}
	defer sess.Release(ctx, st.ID)

	ranked := sidx.Search(search.Query{
		GoalTarget:      commStmt,
		ImportedModules: []string{"Helpers"},
		Mode:            search.ModeStructural,
		Limit:           8,
	})
	// Force tainted_comm to position 0 to exercise axiom-policy rejection during VerifyCandidates.
	taintedHit := search.Hit{Name: "tainted_comm", Module: "Helpers", Kind: "theorem"}
	orderedHits := []search.Hit{taintedHit}
	for _, h := range ranked {
		if h.Name != "tainted_comm" && !h.MissingImport {
			orderedHits = append(orderedHits, h)
		}
	}

	policy := axioms.CoreAxiomPolicy()
	vres, err := search.VerifyCandidates(ctx, sess, st.ID, orderedHits, search.VerifyOptions{
		TraceID:   "live-comm-search",
		Module:    "Helpers",
		Statement: commStmt,
		Policy:    &policy,
	})
	if err != nil {
		t.Fatalf("VerifyCandidates: %v", err)
	}
	if !vres.Verified || vres.Winner == nil || vres.Evidence == nil {
		t.Fatalf("expected verified winner, got %+v", vres)
	}
	if vres.Winner.Candidate != "add_comm_wrap" {
		t.Fatalf("winner = %q, want add_comm_wrap (tainted_comm must be rejected by CoreAxiomPolicy)", vres.Winner.Candidate)
	}
	if !vres.Trace.ScoreVerified || len(vres.Trace.FinalScript) == 0 {
		t.Fatalf("trace should be ScoreVerified with non-empty FinalScript: %+v", vres.Trace)
	}

	// Confirm tainted_comm attempt was recorded with a policy violation and NOT scored verified.
	sawTaintedRejection := false
	for _, o := range vres.Outcomes {
		if o.Candidate == "tainted_comm" && o.Outcome == prooftrace.OutcomeClosed {
			if o.Verified {
				t.Fatalf("tainted_comm must not be marked Verified")
			}
			if slices.Contains(o.PolicyViolations, "tainted_ax") {
				sawTaintedRejection = true
			}
		}
	}
	if !sawTaintedRejection {
		t.Fatalf("expected tainted_comm policy violation recorded in outcomes: %+v", vres.Outcomes)
	}

	// Confirm base state st was completely isolated from all disposable forks.
	afterSt, err := sess.Goals(ctx, st.ID)
	if err != nil {
		t.Fatalf("sess.Goals(st.ID) after VerifyCandidates: %v", err)
	}
	if afterSt.Complete || len(afterSt.Goals) != 1 {
		t.Fatalf("base state mutated by VerifyCandidates: %+v", afterSt)
	}

	// 2. Verify Progress vs Closed vs NoProgress vs SorryRejected vs Failed distinction.
	introStep, err := sess.Try(ctx, st.ID, "intro a b", proofstate.Budget{})
	if err != nil || !introStep.OK || introStep.State == nil {
		t.Fatalf("intro a b failed: %+v err=%v", introStep, err)
	}
	defer sess.Release(ctx, introStep.State.ID)

	progRes, err := search.VerifyCandidates(ctx, sess, introStep.State.ID, []search.Hit{
		{Name: "step_lemma", Module: "Helpers", Kind: "theorem"},
	}, search.VerifyOptions{
		TraceID:          "live-progress-distinction",
		Module:           "Helpers",
		Statement:        commStmt,
		Templates:        []string{"exact %s", "apply %s"},
		ExtraTactics:     []string{"skip", "sorry"},
		Policy:           &policy,
		TryAllCandidates: true,
	})
	if err != nil {
		t.Fatalf("VerifyCandidates(progress): %v", err)
	}
	if progRes.Verified {
		t.Fatalf("progress-only run must not be Verified")
	}
	if progRes.BestProgress == nil || progRes.BestProgress.Candidate != "step_lemma" || len(progRes.BestProgress.RemainingGoals) != 1 {
		t.Fatalf("expected BestProgress from step_lemma with 1 remaining goal, got %+v", progRes.BestProgress)
	}
	if !strings.Contains(progRes.BestProgress.RemainingGoals[0], "a + 0 = a") {
		t.Fatalf("expected residual goal 'a + 0 = a', got %v", progRes.BestProgress.RemainingGoals)
	}

	seenOutcomes := map[prooftrace.Outcome]bool{}
	for _, step := range progRes.Trace.Steps {
		seenOutcomes[step.Outcome] = true
	}
	for _, want := range []prooftrace.Outcome{
		prooftrace.OutcomeFailed,
		prooftrace.OutcomeProgress,
		prooftrace.OutcomeNoProgress,
		prooftrace.OutcomeSorryRejected,
	} {
		if !seenOutcomes[want] {
			t.Fatalf("missing outcome %q in trace steps: %+v", want, progRes.Trace.Steps)
		}
	}

	// 3. Serialize winning trace to JSON/JSONL, round-trip, and run independent prooftrace.Replay.
	var traceBuf bytes.Buffer
	if err := prooftrace.WriteJSON(&traceBuf, vres.Trace); err != nil {
		t.Fatalf("WriteJSON: %v", err)
	}
	rtTrace, err := prooftrace.ReadJSON(&traceBuf)
	if err != nil {
		t.Fatalf("ReadJSON: %v", err)
	}

	replayOpts := proofstate.OpenOptions{
		Modules:   []string{"Helpers"},
		UseCache:  true,
		Toolchain: &tc,
	}
	replayEv, err := prooftrace.Replay(ctx, root, replayOpts, rtTrace, policy)
	if err != nil {
		t.Fatalf("prooftrace.Replay(winner): %v", err)
	}
	if !replayEv.Verified || replayEv.StatementID != rtTrace.ExpectedStatementID {
		t.Fatalf("unexpected replay evidence: %+v", replayEv)
	}

	// Tampered ExpectedStatementID must be rejected by independent Replay.
	tampered := rtTrace
	tampered.ExpectedStatementID = strings.Repeat("f", 64)
	if badEv, err := prooftrace.Replay(ctx, root, replayOpts, tampered, policy); !errors.Is(err, prooftrace.ErrStatementMismatch) || badEv.Verified {
		t.Fatalf("Replay(tampered) = (verified=%t, err=%v), want ErrStatementMismatch", badEv.Verified, err)
	}

	// Disallowed axiom script must be rejected by independent Replay.
	taintedReplay := rtTrace
	taintedReplay.FinalScript = []string{"exact tainted_comm"}
	if badEv, err := prooftrace.Replay(ctx, root, replayOpts, taintedReplay, policy); !errors.Is(err, prooftrace.ErrPolicyViolation) || badEv.Verified {
		t.Fatalf("Replay(tainted) = (verified=%t, err=%v), want ErrPolicyViolation", badEv.Verified, err)
	}

	// 4. EvaluateTopK across Name vs Structural vs Fork-Verified on local fixture!
	cases := []search.EvalCase{
		{
			ID: "add_comm",
			Query: search.Query{
				GoalTarget:      "∀ (a b : Nat), a + b = b + a",
				ExcludeNames:    []string{"tainted_comm"},
				ImportedModules: []string{"Helpers"},
			},
			Expected:  []string{"add_comm_wrap"},
			Statement: "∀ (a b : Nat), a + b = b + a",
		},
		{
			ID: "mul_zero",
			Query: search.Query{
				GoalTarget:      "∀ (a : Nat), 0 * a = 0",
				ImportedModules: []string{"Helpers"},
			},
			Expected:  []string{"mul_zero_wrap"},
			Statement: "∀ (a : Nat), 0 * a = 0",
		},
		{
			ID: "sub_self",
			Query: search.Query{
				GoalTarget:      "∀ (a : Nat), a - a = 0",
				ImportedModules: []string{"Helpers"},
			},
			Expected:  []string{"sub_self_wrap"},
			Statement: "∀ (a : Nat), a - a = 0",
		},
		{
			ID: "bitvec_zero_add",
			Query: search.Query{
				GoalTarget:      "∀ (x : BitVec 8), x + 0#8 = x",
				ImportedModules: []string{"Helpers"},
			},
			Expected:  []string{"bitvec_zero_add"},
			Statement: "∀ (x : BitVec 8), x + 0#8 = x",
		},
		{
			ID: "and_comm",
			Query: search.Query{
				GoalTarget:      "∀ (p q : Prop), p ∧ q → q ∧ p",
				ImportedModules: []string{"Helpers"},
			},
			Expected:  []string{"and_comm_wrap"},
			Statement: "∀ (p q : Prop), p ∧ q → q ∧ p",
		},
	}

	report, err := search.EvaluateTopK(ctx, sidx, sess, cases, search.VerifyOptions{
		Module:        "Helpers",
		Policy:        &policy,
		MaxCandidates: 5,
	})
	if err != nil {
		t.Fatalf("EvaluateTopK: %v", err)
	}
	t.Logf("Top-K comparison (n=%d): Name=%d/%d/%d (%.0f%%/%.0f%%/%.0f%%) | Structural=%d/%d/%d (%.0f%%/%.0f%%/%.0f%%) | ForkVerified=%d/%d/%d (%.0f%%/%.0f%%/%.0f%%)",
		report.Name.Total,
		report.Name.Top1, report.Name.Top5, report.Name.Top10,
		report.Name.Top1Rate*100, report.Name.Top5Rate*100, report.Name.Top10Rate*100,
		report.Structural.Top1, report.Structural.Top5, report.Structural.Top10,
		report.Structural.Top1Rate*100, report.Structural.Top5Rate*100, report.Structural.Top10Rate*100,
		report.ForkVerified.Top1, report.ForkVerified.Top5, report.ForkVerified.Top10,
		report.ForkVerified.Top1Rate*100, report.ForkVerified.Top5Rate*100, report.ForkVerified.Top10Rate*100,
	)
	for _, c := range report.Cases {
		t.Logf("  case %-16s nameRank=%d structuralRank=%d verifiedRank=%d closed=%t progress=%t",
			c.ID, c.NameRank, c.StructuralRank, c.VerifiedRank, c.VerifiedClosed, c.VerifiedProgress)
	}
	if report.Structural.Top1 < report.Name.Top1 {
		t.Fatalf("expected Structural Top-1 (%d) >= Name Top-1 (%d)", report.Structural.Top1, report.Name.Top1)
	}
	if report.ForkVerified.Top1 != len(cases) {
		t.Fatalf("expected ForkVerified Top-1 == %d, got %d", len(cases), report.ForkVerified.Top1)
	}
}
