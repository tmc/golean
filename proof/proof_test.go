package proof_test

import (
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/tmc/golean/expr"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/proof"
	"github.com/tmc/golean/toolchain"
)

func buildProofFixture(t *testing.T, release string) (string, toolchain.Toolchain) {
	t.Helper()
	if os.Getenv("GOLEAN_TEST_RELEASE") != release {
		t.Skip("set GOLEAN_TEST_RELEASE=" + release)
	}
	ctx := t.Context()
	root := t.TempDir()
	files := map[string]string{
		"lean-toolchain": "leanprover/lean4:" + release + "\n",
		"lakefile.toml":  "name = \"demo\"\n[[lean_lib]]\nname = \"Base\"\n[[lean_lib]]\nname = \"Demo\"\n",
		"Base.lean": `axiom customFact : True
theorem sorryLemma : False := by sorry
theorem baseComm (a b : Nat) : a + b = b + a := by omega
`,
		"Demo.lean": `import Base
theorem demoFact : True := customFact
@[reducible] def redTwo : Nat := 2
def semiTwo : Nat := 2
@[irreducible] def irredTwo : Nat := 2
opaque opqTwo : Nat := 2
def slowTree : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => slowTree n (acc * 2 + 1) + slowTree n (acc * 2 + 2)
`,
	}
	for name, content := range files {
		if err := os.WriteFile(filepath.Join(root, name), []byte(content), 0600); err != nil {
			t.Fatalf("write %s: %v", name, err)
		}
	}
	tc, err := toolchain.Subprocess(ctx, root)
	if err != nil {
		t.Fatalf("Lean %s not available: %v", release, err)
	}
	if res, err := lake.Build(ctx, tc, root, lake.BuildOptions{}, "Demo"); err != nil {
		t.Fatalf("lake build (%s): %v %+v", release, err, res)
	}
	return root, tc
}

func TestNoExpImports(t *testing.T) {
	cmd := exec.Command("go", "list", "-f", "{{range .Deps}}{{.}}\n{{end}}", ".")
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go list: %v\n%s", err, out)
	}
	for _, line := range strings.Split(strings.TrimSpace(string(out)), "\n") {
		if line == "github.com/tmc/golean/exp" || strings.HasPrefix(line, "github.com/tmc/golean/exp/") {
			t.Fatalf("proof must not depend on exp/*, found %q", line)
		}
	}
}

func TestAxiomPolicy(t *testing.T) {
	core := proof.CoreAxiomPolicy()
	tests := []struct {
		name    string
		policy  proof.AxiomPolicy
		axioms  []string
		wantBad []string
	}{
		{"core_ok", core, []string{"propext", "Classical.choice", "Quot.sound"}, nil},
		{"empty_ok", core, nil, nil},
		{"sorry_rejected", core, []string{"propext", "sorryAx"}, []string{"sorryAx"}},
		{"sorry_never_allowed", proof.AxiomPolicy{AllowCore: true, AllowCompiler: true, AllowCustom: []string{"sorryAx"}}, []string{"sorryAx"}, []string{"sorryAx"}},
		{"compiler_rejected_by_core", core, []string{"Lean.ofReduceBool", "Lean.trustCompiler", "Foo._native.bv"}, []string{"Foo._native.bv", "Lean.ofReduceBool", "Lean.trustCompiler"}},
		{"compiler_allowed", proof.AxiomPolicy{AllowCore: true, AllowCompiler: true}, []string{"propext", "Lean.ofReduceBool", "Foo._native.ax"}, nil},
		{"custom_allowlist", proof.AxiomPolicy{AllowCore: true, AllowCustom: []string{"Foreign.ax1"}}, []string{"propext", "Foreign.ax1", "Foreign.ax2"}, []string{"Foreign.ax2"}},
	}
	for _, tc := range tests {
		t.Run(tc.name, func(t *testing.T) {
			got := tc.policy.Disallowed(tc.axioms)
			if !slices.Equal(got, tc.wantBad) {
				t.Fatalf("Disallowed(%v) = %v, want %v", tc.axioms, got, tc.wantBad)
			}
			err := tc.policy.Check(tc.axioms)
			if (err != nil) != (len(tc.wantBad) > 0) {
				t.Fatalf("Check(%v) err=%v, wantBad=%v", tc.axioms, err, tc.wantBad)
			}
		})
	}
}

func TestHandleValidationUnit(t *testing.T) {
	ctx := t.Context()
	var nilEnv *proof.Env
	if _, err := nilEnv.Fork(ctx); !errors.Is(err, proof.ErrStaleHandle) {
		t.Fatalf("nilEnv.Fork = %v, want ErrStaleHandle", err)
	}
	if err := nilEnv.Release(ctx); !errors.Is(err, proof.ErrStaleHandle) {
		t.Fatalf("nilEnv.Release = %v, want ErrStaleHandle", err)
	}

	// Open expression rejections must fail before contacting any worker.
	s := &proof.Session{}
	root := s.Root()
	if root != nil {
		t.Fatal("zero session Root() should be nil")
	}

	badExprs := []struct {
		name string
		e    expr.Expr
		lps  []expr.Name
	}{
		{"nil", nil, nil},
		{"loose_bvar", expr.NewBVar(0), nil},
		{"fvar", expr.NewFVar(expr.StrName("x")), nil},
		{"mvar", expr.NewMVar(expr.StrName("m")), nil},
		{"undeclared_level_param", expr.NewSort(expr.Param(expr.StrName("u"))), nil},
	}
	e := &proof.Env{}
	for _, tc := range badExprs {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := e.PrettyPrint(ctx, tc.lps, tc.e); !errors.Is(err, proof.ErrRejected) && !errors.Is(err, proof.ErrStaleHandle) {
				t.Fatalf("PrettyPrint(%s) = %v", tc.name, err)
			}
		})
	}
}

func TestLiveProofSession_R1bAndR3(t *testing.T) {
	ctx := t.Context()
	rootDir, tc := buildProofFixture(t, "v4.37.1")

	// Startup ctx bounds startup only: cancel startupCtx after Open returns.
	startupCtx, cancelStartup := context.WithTimeout(ctx, 3*time.Minute)
	sess, err := proof.Open(startupCtx, rootDir, proof.OpenOptions{
		Modules:       []string{"Demo"},
		SourceVersion: "r1b-test",
		UseCache:      true,
		Toolchain:     &tc,
	})
	if err != nil {
		cancelStartup()
		t.Fatalf("Open: %v", err)
	}
	cancelStartup()
	defer sess.Close()

	root := sess.Root()
	if root == nil {
		t.Fatal("Root() returned nil")
	}
	if err := root.Release(ctx); !errors.Is(err, proof.ErrRejected) {
		t.Fatalf("root.Release = %v, want ErrRejected", err)
	}

	t.Run("ExprOps_KernelVsMetaAndOpenRejected", func(t *testing.T) {
		// Open expressions rejected with ErrRejected.
		for _, openE := range []expr.Expr{
			expr.NewBVar(0),
			expr.NewFVar(expr.StrName("x")),
			expr.NewMVar(expr.StrName("m")),
		} {
			if _, err := root.PrettyPrint(ctx, nil, openE); !errors.Is(err, proof.ErrRejected) {
				t.Fatalf("PrettyPrint(%v) = %v, want ErrRejected", openE, err)
			}
			if _, err := root.InferType(ctx, nil, openE, proof.EvalOptions{Mode: proof.ModeKernel}); !errors.Is(err, proof.ErrRejected) {
				t.Fatalf("InferType(%v) = %v, want ErrRejected", openE, err)
			}
			if _, err := root.WHNF(ctx, nil, openE, proof.EvalOptions{Mode: proof.ModeKernel}); !errors.Is(err, proof.ErrRejected) {
				t.Fatalf("WHNF(%v) = %v, want ErrRejected", openE, err)
			}
			if _, err := root.IsDefEq(ctx, nil, openE, openE, proof.EvalOptions{Mode: proof.ModeKernel}); !errors.Is(err, proof.ErrRejected) {
				t.Fatalf("IsDefEq(%v) = %v, want ErrRejected", openE, err)
			}
		}

		// ParseExpr + PrettyPrint + InferType.
		parsed, diags, err := root.ParseExpr(ctx, "∀ n : Nat, n + 0 = n")
		if err != nil {
			t.Fatalf("ParseExpr: %v (diags=%+v)", err, diags)
		}
		pp, err := root.PrettyPrint(ctx, nil, parsed)
		if err != nil || !strings.Contains(pp, "Nat") {
			t.Fatalf("PrettyPrint = (%q, %v)", pp, err)
		}
		ty, err := root.InferType(ctx, nil, parsed, proof.EvalOptions{Mode: proof.ModeKernel})
		if err != nil {
			t.Fatalf("InferType(Kernel): %v", err)
		}
		if s, ok := ty.(*expr.Sort); !ok || s.Level.Kind != expr.LevelZero {
			t.Fatalf("InferType(Prop) = %v, want Prop (Sort 0)", ty)
		}

		// Kernel vs Meta IsDefEq & WHNF distinction.
		red := expr.NewConst(expr.StrName("redTwo"))
		semi := expr.NewConst(expr.StrName("semiTwo"))
		irred := expr.NewConst(expr.StrName("irredTwo"))
		opq := expr.NewConst(expr.StrName("opqTwo"))
		two, err := expr.NatLit("2")
		if err != nil {
			t.Fatal(err)
		}

		checks := []struct {
			name string
			lhs  expr.Expr
			opts proof.EvalOptions
			want bool
		}{
			{"kernel_red", red, proof.EvalOptions{Mode: proof.ModeKernel}, true},
			{"kernel_semi", semi, proof.EvalOptions{Mode: proof.ModeKernel}, true},
			{"kernel_irred", irred, proof.EvalOptions{Mode: proof.ModeKernel}, true},
			{"kernel_opaque", opq, proof.EvalOptions{Mode: proof.ModeKernel}, false},
			{"meta_reducible_red", red, proof.EvalOptions{Mode: proof.ModeMeta, Reducibility: proof.ReducibleOnly}, true},
			{"meta_reducible_semi", semi, proof.EvalOptions{Mode: proof.ModeMeta, Reducibility: proof.ReducibleOnly}, false},
			{"meta_default_semi", semi, proof.EvalOptions{Mode: proof.ModeMeta, Reducibility: proof.ReducibleDefault}, true},
			{"meta_default_irred", irred, proof.EvalOptions{Mode: proof.ModeMeta, Reducibility: proof.ReducibleDefault}, false},
			{"meta_all_irred", irred, proof.EvalOptions{Mode: proof.ModeMeta, Reducibility: proof.ReducibleAll}, true},
			{"meta_all_opaque", opq, proof.EvalOptions{Mode: proof.ModeMeta, Reducibility: proof.ReducibleAll}, false},
			{"meta_opaque_red", red, proof.EvalOptions{Mode: proof.ModeMeta, Reducibility: proof.ReducibleOpaque}, false},
		}
		for _, tc := range checks {
			got, err := root.IsDefEq(ctx, nil, tc.lhs, two, tc.opts)
			if err != nil {
				t.Fatalf("IsDefEq(%s): %v", tc.name, err)
			}
			if got != tc.want {
				t.Fatalf("IsDefEq(%s) = %t, want %t", tc.name, got, tc.want)
			}
		}

		// WHNF distinguishes Kernel (unfolds irredTwo) vs Meta ReducibleDefault (leaves irredTwo).
		wKernel, err := root.WHNF(ctx, nil, irred, proof.EvalOptions{Mode: proof.ModeKernel})
		if err != nil {
			t.Fatalf("WHNF(Kernel, irredTwo): %v", err)
		}
		wMeta, err := root.WHNF(ctx, nil, irred, proof.EvalOptions{Mode: proof.ModeMeta, Reducibility: proof.ReducibleDefault})
		if err != nil {
			t.Fatalf("WHNF(Meta, irredTwo): %v", err)
		}
		if expr.Equal(wKernel, irred, true) {
			t.Fatalf("Kernel WHNF did not reduce irredTwo: %v", wKernel)
		}
		if !expr.Equal(wMeta, irred, true) {
			t.Fatalf("Meta Default WHNF unexpectedly reduced irredTwo: %v", wMeta)
		}
	})

	t.Run("Elaborate_CheckProof_And_NegativeControls", func(t *testing.T) {
		prop, err := root.Elaborate(ctx, "∀ n : Nat, n + 0 = n")
		if err != nil {
			t.Fatalf("Elaborate: %v", err)
		}
		if prop.StatementID == "" || prop.Type == nil {
			t.Fatalf("incomplete ElaboratedProp: %+v", prop)
		}
		res, err := root.CheckProof(ctx, prop, "simp", proof.CoreAxiomPolicy())
		if err != nil {
			t.Fatalf("CheckProof(simp): %v", err)
		}
		if !res.Proved || res.StatementID != prop.StatementID || res.BodyID == "" || res.Provenance.BuildSHA256 == "" {
			t.Fatalf("unexpected ProofResult: %+v", res)
		}

		// Wrong hypothesis / bad proof rejected.
		if _, err := root.CheckProof(ctx, prop, "exact Nat.zero", proof.CoreAxiomPolicy()); !errors.Is(err, proof.ErrRejected) {
			t.Fatalf("CheckProof(wrong) = %v, want ErrRejected", err)
		}
		// Incomplete proof rejected.
		if _, err := root.CheckProof(ctx, prop, "intro n", proof.CoreAxiomPolicy()); !errors.Is(err, proof.ErrNotComplete) {
			t.Fatalf("CheckProof(incomplete) = %v, want ErrNotComplete", err)
		}
		// sorry rejected unconditionally, even if listed in AllowCustom.
		if _, err := root.CheckProof(ctx, prop, "sorry", proof.AxiomPolicy{AllowCore: true, AllowCustom: []string{"sorryAx"}}); !errors.Is(err, proof.ErrHasSorry) {
			t.Fatalf("CheckProof(sorry) = %v, want ErrHasSorry", err)
		}

		// Transitive sorry rejected.
		falseProp, err := root.Elaborate(ctx, "False")
		if err != nil {
			t.Fatalf("Elaborate(False): %v", err)
		}
		if _, err := root.CheckProof(ctx, falseProp, "exact sorryLemma", proof.CoreAxiomPolicy()); !errors.Is(err, proof.ErrHasSorry) {
			t.Fatalf("CheckProof(sorryLemma) = %v, want ErrHasSorry", err)
		}

		// Disallowed custom axiom rejected, allowed when explicitly permitted.
		trueProp, err := root.Elaborate(ctx, "True")
		if err != nil {
			t.Fatalf("Elaborate(True): %v", err)
		}
		if _, err := root.CheckProof(ctx, trueProp, "exact demoFact", proof.CoreAxiomPolicy()); !errors.Is(err, proof.ErrPolicyViolation) {
			t.Fatalf("CheckProof(demoFact, core) = %v, want ErrPolicyViolation", err)
		}
		if res, err := root.CheckProof(ctx, trueProp, "exact demoFact", proof.AxiomPolicy{AllowCore: true, AllowCustom: []string{"customFact"}}); err != nil || !res.Proved {
			t.Fatalf("CheckProof(demoFact, custom allowed) = (%+v, %v)", res, err)
		}

		// Cross-env / released env ElaboratedProp must return ErrStaleHandle.
		forked, err := root.Fork(ctx)
		if err != nil {
			t.Fatalf("Fork: %v", err)
		}
		if _, err := forked.CheckProof(ctx, prop, "simp", proof.CoreAxiomPolicy()); !errors.Is(err, proof.ErrStaleHandle) {
			t.Fatalf("CheckProof(prop from parent on fork) = %v, want ErrStaleHandle", err)
		}
		forkProp, err := forked.Elaborate(ctx, "True")
		if err != nil {
			t.Fatalf("forked.Elaborate: %v", err)
		}
		if err := forked.Release(ctx); err != nil {
			t.Fatalf("forked.Release: %v", err)
		}
		if _, err := forked.CheckProof(ctx, forkProp, "trivial", proof.CoreAxiomPolicy()); !errors.Is(err, proof.ErrStaleHandle) {
			t.Fatalf("CheckProof on released Env = %v, want ErrStaleHandle", err)
		}
	})

	t.Run("IsolatedEnvBranches_NoLeakage", func(t *testing.T) {
		sibling, err := root.Fork(ctx)
		if err != nil {
			t.Fatalf("Fork sibling: %v", err)
		}
		defer sibling.Release(ctx)

		thmName := expr.StrName("Client", "add_zero_client")
		branch, info, err := root.DefineTheorem(ctx, thmName, "∀ n : Nat, n + 0 = n", "simp", proof.CoreAxiomPolicy())
		if err != nil {
			t.Fatalf("DefineTheorem: %v", err)
		}
		defer branch.Release(ctx)
		if !info.Name.Equal(thmName) || info.Kind != "theorem" {
			t.Fatalf("unexpected DeclInfo: %+v", info)
		}

		// Present in branch, absent in root and sibling.
		if _, err := branch.Lookup(ctx, thmName); err != nil {
			t.Fatalf("branch.Lookup: %v", err)
		}
		if _, err := root.Lookup(ctx, thmName); !errors.Is(err, proof.ErrRejected) {
			t.Fatalf("root.Lookup leaked declaration: %v", err)
		}
		if _, err := sibling.Lookup(ctx, thmName); !errors.Is(err, proof.ErrRejected) {
			t.Fatalf("sibling.Lookup leaked declaration: %v", err)
		}

		// Reuse declaration on branch.
		thm2 := expr.StrName("Client", "add_zero_twice")
		branch2, info2, err := branch.DefineTheorem(ctx, thm2, "∀ n : Nat, (n + 0) + 0 = n", "intro n; exact Eq.trans (Client.add_zero_client (n + 0)) (Client.add_zero_client n)", proof.CoreAxiomPolicy())
		if err != nil {
			t.Fatalf("DefineTheorem reuse: %v", err)
		}
		defer branch2.Release(ctx)
		if !slices.Contains(info2.Dependencies, "Client.add_zero_client") {
			t.Fatalf("expected dependency on Client.add_zero_client, got %v", info2.Dependencies)
		}

		// Failed DefineTheorem / AddDecl does NOT leak into branch or root.
		badName := expr.StrName("Client", "leaked_bad")
		if b, _, err := branch.DefineTheorem(ctx, badName, "∀ n : Nat, n + 0 = 1", "simp", proof.CoreAxiomPolicy()); err == nil || b != nil {
			t.Fatalf("expected failed DefineTheorem, got b=%v err=%v", b, err)
		}
		if _, err := branch.Lookup(ctx, badName); !errors.Is(err, proof.ErrRejected) {
			t.Fatalf("failed theorem leaked into branch: %v", err)
		}
		if b, _, err := branch.DefineTheorem(ctx, badName, "True", "sorry", proof.CoreAxiomPolicy()); !errors.Is(err, proof.ErrHasSorry) || b != nil {
			t.Fatalf("sorry theorem = (%v, %v), want ErrHasSorry", b, err)
		}
		if _, err := branch.Lookup(ctx, badName); !errors.Is(err, proof.ErrRejected) {
			t.Fatalf("sorry theorem leaked into branch: %v", err)
		}

		// Pure AST AddDecl works and isolates.
		propTrue := expr.NewConst(expr.StrName("True"))
		proofTrue := expr.NewConst(expr.StrName("True", "intro"))
		astName := expr.StrName("Client", "ast_true")
		astDecl := &expr.TheoremDecl{Name: astName, Type: propTrue, Value: proofTrue}
		if _, err := root.CheckDecl(ctx, astDecl, proof.CoreAxiomPolicy()); err != nil {
			t.Fatalf("CheckDecl: %v", err)
		}
		if _, err := root.Lookup(ctx, astName); !errors.Is(err, proof.ErrRejected) {
			t.Fatalf("CheckDecl mutated root: %v", err)
		}
		astBranch, _, err := root.AddDecl(ctx, astDecl, proof.CoreAxiomPolicy())
		if err != nil {
			t.Fatalf("AddDecl: %v", err)
		}
		if _, err := astBranch.Lookup(ctx, astName); err != nil {
			t.Fatalf("astBranch.Lookup: %v", err)
		}
		if _, err := root.Lookup(ctx, astName); !errors.Is(err, proof.ErrRejected) {
			t.Fatalf("AddDecl mutated root: %v", err)
		}
		if err := astBranch.Release(ctx); err != nil {
			t.Fatalf("astBranch.Release: %v", err)
		}
		if _, err := astBranch.Lookup(ctx, astName); !errors.Is(err, proof.ErrStaleHandle) {
			t.Fatalf("Lookup on released astBranch = %v, want ErrStaleHandle", err)
		}
	})

	t.Run("InteractiveCheckpoints_And_IndependentReplay", func(t *testing.T) {
		st, err := root.StartGoal(ctx, "∀ (a b : Nat), a + b = b + a")
		if err != nil {
			t.Fatalf("StartGoal: %v", err)
		}
		forkID, err := sess.ForkState(ctx, st.ID)
		if err != nil {
			t.Fatalf("ForkState: %v", err)
		}
		rs, err := sess.TryMany(ctx, st.ID, []string{"exact Nat.zero", "intro a b; exact Nat.add_comm a b"}, proof.Budget{})
		if err != nil {
			t.Fatalf("TryMany: %v", err)
		}
		if rs[0].OK || !rs[1].OK || !rs[1].State.Complete {
			t.Fatalf("unexpected TryMany results: %+v", rs)
		}
		decl, script, err := sess.Extract(ctx, rs[1].State.ID)
		if err != nil {
			t.Fatalf("Extract: %v", err)
		}
		if decl == nil || len(script) != 1 {
			t.Fatalf("unexpected Extract: decl=%v script=%v", decl, script)
		}
		ev, err := sess.VerifyReplay(ctx, rs[1].State.ID, proof.CoreAxiomPolicy())
		if err != nil {
			t.Fatalf("VerifyReplay: %v", err)
		}
		if !ev.Verified || !ev.FreshProcessOK || !ev.KernelChecked || ev.KernelStatus != "proved" {
			t.Fatalf("unexpected ReplayEvidence: %+v", ev)
		}
		if err := sess.ReleaseState(ctx, forkID, st.ID); err != nil {
			t.Fatalf("ReleaseState: %v", err)
		}
		if _, err := sess.Goals(ctx, forkID); !errors.Is(err, proof.ErrStaleHandle) {
			t.Fatalf("Goals(released) = %v, want ErrStaleHandle", err)
		}

		// Policy violation on VerifyReplay returns ErrPolicyViolation.
		stFact, err := root.StartGoal(ctx, "True")
		if err != nil {
			t.Fatalf("StartGoal(True): %v", err)
		}
		stepFact, err := sess.Try(ctx, stFact.ID, "exact demoFact", proof.Budget{})
		if err != nil || !stepFact.OK {
			t.Fatalf("Try(exact demoFact): err=%v res=%+v", err, stepFact)
		}
		if evBad, err := sess.VerifyReplay(ctx, stepFact.State.ID, proof.CoreAxiomPolicy()); !errors.Is(err, proof.ErrPolicyViolation) || evBad.Verified {
			t.Fatalf("VerifyReplay(demoFact, core) = (%+v, %v), want ErrPolicyViolation", evBad, err)
		}
	})

	t.Run("FindLemmas_PolicyAndTargetExclusion", func(t *testing.T) {
		hits, err := root.FindLemmas(ctx, proof.LemmaQuery{
			HeadConst:    "Eq",
			GoalTarget:   "a + b = b + a",
			ExcludeNames: []string{"baseComm"},
			Limit:        10,
		})
		if err != nil {
			t.Fatalf("FindLemmas: %v", err)
		}
		for _, h := range hits {
			if h.Name.String() == "baseComm" || h.Name.String() == "sorryLemma" {
				t.Fatalf("excluded/sorry lemma leaked into FindLemmas: %+v", h)
			}
			if err := proof.CoreAxiomPolicy().Check(h.Axioms); err != nil {
				t.Fatalf("disallowed lemma returned by FindLemmas: %+v (%v)", h, err)
			}
		}

		// Custom-axiom demoFact excluded under CoreAxiomPolicy, included when customFact allowed.
		coreHits, err := root.FindLemmas(ctx, proof.LemmaQuery{
			RequireConsts: []string{"True"},
			HeadConst:     "demoFact",
			Limit:         5,
		})
		if err != nil {
			t.Fatalf("FindLemmas(core): %v", err)
		}
		for _, h := range coreHits {
			if h.Name.String() == "demoFact" {
				t.Fatalf("demoFact should be excluded under CoreAxiomPolicy: %+v", h)
			}
		}
		allowedPolicy := proof.AxiomPolicy{AllowCore: true, AllowCustom: []string{"customFact"}}
		customHits, err := root.FindLemmas(ctx, proof.LemmaQuery{
			HeadConst: "demoFact",
			Policy:    &allowedPolicy,
			Limit:     5,
		})
		if err != nil {
			t.Fatalf("FindLemmas(custom): %v", err)
		}
		foundDemo := false
		for _, h := range customHits {
			if h.Name.String() == "demoFact" {
				foundDemo = true
			}
		}
		if !foundDemo {
			t.Fatalf("expected demoFact when customFact allowed, got %+v", customHits)
		}
	})

	t.Run("CrossSessionAndRestartStaleHandles", func(t *testing.T) {
		sess2, err := proof.Open(ctx, rootDir, proof.OpenOptions{
			Modules:   []string{"Demo"},
			UseCache:  true,
			Toolchain: &tc,
		})
		if err != nil {
			t.Fatalf("Open sess2: %v", err)
		}
		defer sess2.Close()

		prop1, err := root.Elaborate(ctx, "True")
		if err != nil {
			t.Fatalf("Elaborate: %v", err)
		}
		if _, err := sess2.Root().CheckProof(ctx, prop1, "trivial", proof.CoreAxiomPolicy()); !errors.Is(err, proof.ErrStaleHandle) {
			t.Fatalf("cross-session CheckProof = %v, want ErrStaleHandle", err)
		}

		branch, err := root.Fork(ctx)
		if err != nil {
			t.Fatalf("Fork: %v", err)
		}
		if err := sess.Restart(ctx); err != nil {
			t.Fatalf("Restart: %v", err)
		}
		if _, err := branch.Lookup(ctx, expr.StrName("Nat", "add")); !errors.Is(err, proof.ErrStaleHandle) {
			t.Fatalf("branch after Restart = %v, want ErrStaleHandle", err)
		}
		if _, err := root.Lookup(ctx, expr.StrName("Nat", "add")); !errors.Is(err, proof.ErrStaleHandle) {
			t.Fatalf("old root after Restart = %v, want ErrStaleHandle", err)
		}
		if _, err := sess.Root().Lookup(ctx, expr.StrName("Nat", "add")); err != nil {
			t.Fatalf("new Root() after Restart: %v", err)
		}
	})

	t.Run("ConcurrentCloseIdempotent", func(t *testing.T) {
		var wg sync.WaitGroup
		for range 4 {
			wg.Add(1)
			go func() {
				defer wg.Done()
				_ = sess.Close()
			}()
		}
		wg.Wait()
		if _, err := sess.Root().Elaborate(ctx, "True"); !errors.Is(err, proof.ErrSessionClosed) {
			t.Fatalf("Elaborate after Close = %v, want ErrSessionClosed", err)
		}
	})
}
