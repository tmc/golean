package consumer_test

import (
	"context"
	"errors"
	"math/big"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/tmc/golean"
	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/editor"
	"github.com/tmc/golean/environment"
	"github.com/tmc/golean/expr"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/liblean"
	"github.com/tmc/golean/proof"
	"github.com/tmc/golean/replay"
	"github.com/tmc/golean/toolchain"
	"github.com/tmc/golean/worker"
)

func TestConsumerExprAST(t *testing.T) {
	u := expr.StrName("u")
	ty := expr.NewForall(
		expr.StrName("α"),
		expr.NewSort(expr.Succ(expr.Param(u))),
		expr.Arrow(expr.NewBVar(0), expr.NewBVar(1)),
		expr.BinderImplicit,
	)
	val := expr.NewLam(
		expr.StrName("α"),
		expr.NewSort(expr.Succ(expr.Param(u))),
		expr.NewLam(expr.StrName("x"), expr.NewBVar(0), expr.NewBVar(0), expr.BinderDefault),
		expr.BinderImplicit,
	)
	thm := &expr.TheoremDecl{
		Name:   expr.StrName("Consumer", "id"),
		Params: []expr.Name{u},
		Type:   ty,
		Value:  val,
	}
	if err := thm.Validate(); err != nil {
		t.Fatalf("valid theorem failed Validate: %v", err)
	}

	h1, err := expr.CanonicalHash(ty, []expr.Name{u})
	if err != nil {
		t.Fatal(err)
	}
	v := expr.StrName("v")
	tyRenamed := expr.InstantiateLevelParams(ty, []expr.Name{u}, []expr.Level{expr.Param(v)})
	h2, err := expr.CanonicalHash(tyRenamed, []expr.Name{v})
	if err != nil {
		t.Fatal(err)
	}
	if h1 != h2 {
		t.Fatalf("CanonicalHash changed on universe rename: %s != %s", h1, h2)
	}

	// Abstract / InstantiateRev round-trip.
	xID := expr.StrName("x")
	body := expr.NewApp(expr.NewConst(expr.StrName("Nat", "succ")), expr.NewFVar(xID))
	abs := expr.Abstract(body, xID)
	if !expr.HasLooseBVars(abs) || expr.HasFVars(abs) {
		t.Fatalf("Abstract produced unexpected binders: %s", abs)
	}
	roundTrip := expr.InstantiateRev(abs, expr.NewFVar(xID))
	if !expr.Equal(roundTrip, body, true) {
		t.Fatalf("InstantiateRev(Abstract) = %s, want %s", roundTrip, body)
	}

	// Negative validation controls.
	badDecls := []expr.Decl{
		&expr.TheoremDecl{Name: expr.StrName("Bad", "fvar"), Type: expr.NewFVar(xID), Value: expr.NewSort(expr.Zero())},
		&expr.TheoremDecl{Name: expr.StrName("Bad", "mvar"), Type: expr.NewMVar(xID), Value: expr.NewSort(expr.Zero())},
		&expr.TheoremDecl{Name: expr.StrName("Bad", "loose"), Type: expr.NewBVar(0), Value: expr.NewSort(expr.Zero())},
		&expr.TheoremDecl{Name: expr.StrName("Bad", "undefParam"), Type: expr.NewSort(expr.Param(u)), Value: expr.NewSort(expr.Zero())},
	}
	for _, d := range badDecls {
		if err := d.Validate(); err == nil {
			t.Fatalf("Validate(%s) succeeded unexpectedly", d.DeclName())
		}
	}
}

func TestConsumerPoliciesAndHandlesUnit(t *testing.T) {
	policy := proof.AxiomPolicy{
		AllowCore:   true,
		AllowCustom: []string{"sorryAx", "Allowed.ax"},
	}
	if err := policy.Check([]string{"propext", "Allowed.ax"}); err != nil {
		t.Fatalf("allowed axioms failed: %v", err)
	}
	if bad := policy.Disallowed([]string{"propext", "sorryAx", "Other.ax"}); !slices.Equal(bad, []string{"Other.ax", "sorryAx"}) {
		t.Fatalf("Disallowed = %v, want [Other.ax sorryAx]", bad)
	}

	if _, err := lean.NewNat(nil); err == nil {
		t.Fatal("NewNat(nil) succeeded")
	}
	if _, err := lean.NewNat(big.NewInt(-1)); err == nil {
		t.Fatal("NewNat(-1) succeeded")
	}
	if _, err := lean.WrapClosure(lean.Box(0)); err == nil {
		t.Fatal("WrapClosure(Box(0)) succeeded")
	}
	if _, err := lean.NewCallback(func(args ...lean.Object) (lean.Object, error) {
		return lean.Box(0), nil
	}, 0); err == nil {
		t.Fatal("NewCallback(arity=0) succeeded")
	}
	if _, err := lean.NewIOCallback(func(args ...lean.Object) (lean.Object, error) {
		return lean.Box(0), nil
	}, 8); err == nil {
		t.Fatal("NewIOCallback(arity=8) succeeded")
	}
}

func TestConsumerNoExpOrInternalImports(t *testing.T) {
	directCmd := exec.Command("go", "list", "-f", "{{range .Imports}}{{.}}\n{{end}}{{range .TestImports}}{{.}}\n{{end}}", ".")
	directCmd.Env = append(os.Environ(), "GOWORK=off")
	directOut, err := directCmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go list direct imports: %v\n%s", err, directOut)
	}
	for line := range strings.SplitSeq(strings.TrimSpace(string(directOut)), "\n") {
		if strings.HasPrefix(line, "github.com/tmc/golean/internal/") {
			t.Fatalf("consumer directly imported internal package %q", line)
		}
	}

	depsCmd := exec.Command("go", "list", "-f", "{{range .TestImports}}{{.}}\n{{end}}{{range .Deps}}{{.}}\n{{end}}", ".")
	depsCmd.Env = append(os.Environ(), "GOWORK=off")
	depsOut, err := depsCmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go list deps: %v\n%s", err, depsOut)
	}
	for line := range strings.SplitSeq(strings.TrimSpace(string(depsOut)), "\n") {
		if line == "github.com/tmc/golean/exp" || strings.HasPrefix(line, "github.com/tmc/golean/exp/") {
			t.Fatalf("consumer test depends on experimental package %q", line)
		}
	}
}

func copyLeanFixture(t *testing.T) string {
	t.Helper()
	srcDir := filepath.Join("leanproj")
	dstDir := t.TempDir()
	for _, name := range []string{"lean-toolchain", "lakefile.toml", "Consumer.lean"} {
		data, err := os.ReadFile(filepath.Join(srcDir, name))
		if err != nil {
			t.Fatalf("read %s: %v", name, err)
		}
		if err := os.WriteFile(filepath.Join(dstDir, name), data, 0600); err != nil {
			t.Fatalf("write %s: %v", name, err)
		}
	}
	return dstDir
}

func TestConsumerLiveEndToEnd(t *testing.T) {
	if testing.Short() {
		t.Skip("short: requires Lean v4.37.1 toolchain")
	}
	if rel := os.Getenv("GOLEAN_TEST_RELEASE"); rel != "" && rel != liblean.HeaderRelease {
		t.Skipf("GOLEAN_TEST_RELEASE=%s != %s", rel, liblean.HeaderRelease)
	}
	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Minute)
	defer cancel()

	dir := copyLeanFixture(t)
	tc, err := toolchain.Subprocess(ctx, dir)
	if err != nil {
		t.Skipf("Lean toolchain not installed: %v", err)
	}
	if err := lake.Check(ctx, tc, dir); err != nil {
		t.Fatalf("lake.Check: %v", err)
	}
	if _, err := lake.Build(ctx, tc, dir, lake.BuildOptions{}, "Consumer"); err != nil {
		t.Fatalf("lake.Build: %v", err)
	}

	// 1. Worker quiet command check.
	out, err := worker.RunQuiet(ctx, tc.Command(ctx, "lean", "--version"), nil, 64<<10)
	if err != nil || !strings.Contains(string(out), "4.37.1") {
		t.Fatalf("worker.RunQuiet lean --version = (%q, %v)", out, err)
	}

	// 2. Environment session + AST bridges + negative controls.
	envSess, err := environment.OpenSession(ctx, tc, dir)
	if err != nil {
		t.Fatalf("environment.OpenSession: %v", err)
	}
	defer envSess.Close()

	names, err := envSess.List(ctx, "Consumer")
	if err != nil {
		t.Fatalf("envSess.List: %v", err)
	}
	if !slices.Contains(names, "Consumer.add_zero_thm") {
		t.Fatalf("missing Consumer.add_zero_thm in %v", names)
	}
	decl, err := envSess.Lookup(ctx, "Consumer", "Consumer.add_zero_thm")
	if err != nil {
		t.Fatalf("envSess.Lookup: %v", err)
	}
	tyAST, err := decl.TypeAST()
	if err != nil {
		t.Fatalf("TypeAST: %v", err)
	}
	if _, err := decl.BodyAST(); err != nil {
		t.Fatalf("BodyAST: %v", err)
	}
	if expr.HasSorry(tyAST) {
		t.Fatal("add_zero_thm type unexpectedly references sorry")
	}
	if _, err := envSess.Lookup(ctx, "Consumer", "Consumer.doesNotExist"); !errors.Is(err, environment.ErrQuery) {
		t.Fatalf("missing decl err = %v, want ErrQuery", err)
	}
	if err := envSess.Close(); err != nil {
		t.Fatalf("envSess.Close: %v", err)
	}
	if err := envSess.Close(); err != nil {
		t.Fatalf("envSess second Close: %v", err)
	}
	if _, err := envSess.List(ctx, "Consumer"); !errors.Is(err, environment.ErrSessionClosed) {
		t.Fatalf("List after Close = %v, want ErrSessionClosed", err)
	}

	// 3. Compiler inspection.
	rec, err := compiler.Inspect(ctx, tc, dir, "Consumer")
	if err != nil {
		t.Fatalf("compiler.Inspect: %v", err)
	}
	desc, err := rec.Decode()
	if err != nil {
		t.Fatalf("rec.Decode: %v", err)
	}
	var foundExport bool
	for _, e := range desc.Exports {
		if e.Export == "consumer_add" {
			foundExport = true
			break
		}
	}
	if !foundExport {
		t.Fatalf("consumer_add missing from exports: %+v", desc.Exports)
	}

	// 4. Proof session: ModeKernel vs ModeMeta, isolated *Env, DefineTheorem, FindLemmas, VerifyReplay.
	ps, err := proof.Open(ctx, dir, proof.OpenOptions{
		Modules:   []string{"Consumer"},
		UseCache:  true,
		Toolchain: &tc,
	})
	if err != nil {
		t.Fatalf("proof.Open: %v", err)
	}
	defer ps.Close()

	root := ps.Root()
	redConst := expr.NewConst(expr.StrName("Consumer", "redVal"))
	irredConst := expr.NewConst(expr.StrName("Consumer", "irredVal"))
	seven := mustNatLit(t, "7")

	redEq, err := root.IsDefEq(ctx, nil, redConst, seven, proof.EvalOptions{Mode: proof.ModeMeta, Reducibility: proof.ReducibleOnly})
	if err != nil {
		t.Fatalf("ModeMeta ReducibleOnly IsDefEq(redVal): %v", err)
	}
	if !redEq {
		t.Fatal("ModeMeta ReducibleOnly failed to unfold @[reducible] redVal")
	}
	metaOnly, err := root.IsDefEq(ctx, nil, irredConst, seven, proof.EvalOptions{Mode: proof.ModeMeta, Reducibility: proof.ReducibleOnly})
	if err != nil {
		t.Fatalf("ModeMeta ReducibleOnly IsDefEq: %v", err)
	}
	if metaOnly {
		t.Fatal("ModeMeta ReducibleOnly unexpectedly unfolded @[irreducible] irredVal")
	}
	kernelEq, err := root.IsDefEq(ctx, nil, irredConst, seven, proof.EvalOptions{Mode: proof.ModeKernel})
	if err != nil {
		t.Fatalf("ModeKernel IsDefEq: %v", err)
	}
	if !kernelEq {
		t.Fatal("ModeKernel IsDefEq failed to unfold irredVal")
	}

	prop, err := root.Elaborate(ctx, "∀ n : Nat, n + 0 = n")
	if err != nil {
		t.Fatalf("Elaborate: %v", err)
	}
	if res, err := root.CheckProof(ctx, prop, "simp", proof.CoreAxiomPolicy()); err != nil || !res.Proved {
		t.Fatalf("CheckProof(simp) = (%+v, %v)", res, err)
	}
	if _, err := root.CheckProof(ctx, prop, "exact Nat.zero", proof.CoreAxiomPolicy()); !errors.Is(err, proof.ErrRejected) {
		t.Fatalf("wrong proof err = %v, want ErrRejected", err)
	}
	if _, err := root.CheckProof(ctx, prop, "sorry", proof.AxiomPolicy{AllowCore: true, AllowCustom: []string{"sorryAx"}}); !errors.Is(err, proof.ErrHasSorry) {
		t.Fatalf("sorry proof err = %v, want ErrHasSorry", err)
	}
	customProp, err := root.Elaborate(ctx, "True")
	if err != nil {
		t.Fatalf("Elaborate True: %v", err)
	}
	if _, err := root.CheckProof(ctx, customProp, "exact Consumer.customAx", proof.CoreAxiomPolicy()); !errors.Is(err, proof.ErrPolicyViolation) {
		t.Fatalf("customAx under CoreAxiomPolicy err = %v, want ErrPolicyViolation", err)
	}

	sibling, err := root.Fork(ctx)
	if err != nil {
		t.Fatalf("root.Fork: %v", err)
	}
	defer sibling.Release(ctx)

	newName := expr.StrName("Consumer", "client_thm")
	branch, _, err := root.DefineTheorem(ctx, newName, "∀ n : Nat, n + 0 = n", "simp", proof.CoreAxiomPolicy())
	if err != nil {
		t.Fatalf("DefineTheorem: %v", err)
	}
	if _, err := root.Lookup(ctx, newName); !errors.Is(err, proof.ErrRejected) {
		t.Fatalf("declaration leaked to root: %v", err)
	}
	if _, err := sibling.Lookup(ctx, newName); !errors.Is(err, proof.ErrRejected) {
		t.Fatalf("declaration leaked to sibling: %v", err)
	}
	if err := branch.Release(ctx); err != nil {
		t.Fatalf("branch.Release: %v", err)
	}
	if _, err := branch.Lookup(ctx, newName); !errors.Is(err, proof.ErrStaleHandle) {
		t.Fatalf("released branch lookup err = %v, want ErrStaleHandle", err)
	}

	// Lemma retrieval + tactic search + independent replay.
	hits, err := root.FindLemmas(ctx, proof.LemmaQuery{
		GoalTarget: "∀ (a b : Nat), a + b = b + a",
		HeadConst:  "comm_helper",
		Limit:      5,
	})
	if err != nil {
		t.Fatalf("FindLemmas: %v", err)
	}
	if len(hits) == 0 {
		t.Fatal("expected policy-compliant lemma hit")
	}
	for _, h := range hits {
		if strings.Contains(h.Name.String(), "usesSorry") || strings.Contains(h.Name.String(), "usesCustom") {
			t.Fatalf("unsafe lemma leaked into FindLemmas: %+v", h)
		}
	}
	st, err := root.StartGoal(ctx, "∀ (a b : Nat), a + b = b + a")
	if err != nil {
		t.Fatalf("StartGoal: %v", err)
	}
	results, err := ps.TryMany(ctx, st.ID, []string{"exact Nat.zero", "intro a b; exact Consumer.comm_helper a b"}, proof.Budget{})
	if err != nil {
		t.Fatalf("TryMany: %v", err)
	}
	if results[0].OK || !results[1].OK || results[1].State == nil || !results[1].State.Complete {
		t.Fatalf("unexpected TryMany results: %+v", results)
	}
	ev, err := ps.VerifyReplay(ctx, results[1].State.ID, proof.CoreAxiomPolicy())
	if err != nil || !ev.Verified || !ev.FreshProcessOK || !ev.KernelChecked {
		t.Fatalf("VerifyReplay = (%+v, %v)", ev, err)
	}

	// 5. Editor session.
	ed, err := editor.OpenDetached(ctx, filepath.Join(dir, "Consumer.lean"))
	if err != nil {
		t.Fatalf("editor.OpenDetached: %v", err)
	}
	defer ed.Close()
	rep, err := ed.Check(ctx, 1, "def ok : Nat := 1\n", nil)
	if err != nil || len(rep.Diagnostics) != 0 {
		t.Fatalf("editor Check valid = (%+v, %v)", rep, err)
	}
	if _, err := ed.Check(ctx, 1, "def bad : Nat := \"x\"\n", nil); !errors.Is(err, editor.ErrStaleVersion) {
		t.Fatalf("stale version err = %v, want ErrStaleVersion", err)
	}
	if err := ed.Close(); err != nil {
		t.Fatalf("editor Close: %v", err)
	}
	if err := ed.Close(); err != nil {
		t.Fatalf("editor second Close: %v", err)
	}

	// 6. Replay check & negative policy rejection.
	rp := replay.Project{Dir: dir, Revision: tc.Profile.Revision, Env: tc.Command(ctx, "lean").Env}
	lcRes, err := rp.CheckAllowed(ctx, dir, "Consumer", nil, nil)
	if err != nil || lcRes == nil || lcRes.Status != replay.Passed {
		t.Fatalf("replay.CheckAllowed(leanchecker) = (%+v, %v)", lcRes, err)
	}
	rRes, err := rp.CheckAllowed(ctx, dir, "Consumer", []string{"Consumer.add_zero_thm"}, []string{"propext"})
	if rRes != nil && rRes.Status == replay.Missing {
		if err == nil {
			t.Fatalf("replay.CheckAllowed returned Status=%s with nil error", rRes.Status)
		}
		t.Logf("nanoda_bin/lean4export unavailable; replay.CheckAllowed explicitly refused: %v", err)
	} else if err != nil || rRes == nil || rRes.Status != replay.Passed {
		t.Fatalf("replay.CheckAllowed = (%+v, %v)", rRes, err)
	}
	if _, err := rp.CheckAllowed(ctx, dir, "Consumer", []string{"Consumer.add_zero_thm"}, []string{"sorryAx"}); err == nil {
		t.Fatal("replay.CheckAllowed accepted sorryAx")
	}
}

func TestConsumerLiveNative(t *testing.T) {
	if lib := os.Getenv("GOLEAN_CONSUMER_NATIVE_LIB"); lib != "" {
		runNativeChecksInProcess(t, lib)
		return
	}
	if testing.Short() {
		t.Skip("short: builds native Lean shared library")
	}
	if rel := os.Getenv("GOLEAN_TEST_RELEASE"); rel != "" && rel != liblean.HeaderRelease {
		t.Skipf("GOLEAN_TEST_RELEASE=%s != %s", rel, liblean.HeaderRelease)
	}

	ctx, cancel := context.WithTimeout(t.Context(), 5*time.Minute)
	defer cancel()
	dir := copyLeanFixture(t)
	tc, err := toolchain.Open(ctx, liblean.HeaderRelease)
	if err != nil {
		t.Skipf("native toolchain %s unavailable: %v", liblean.HeaderRelease, err)
	}
	if _, err := tc.CheckRuntime(); err != nil {
		t.Fatalf("CheckRuntime: %v", err)
	}

	lib := filepath.Join(dir, "libconsumer.so")
	if runtime.GOOS == "darwin" {
		lib = filepath.Join(dir, "libconsumer.dylib")
	}
	libdir := filepath.Dir(tc.RuntimePath())
	for _, args := range [][]string{
		{"lean", "-c", "Consumer.c", "Consumer.lean"},
		{"leanc", "-DLEAN_EXPORTING", "-fPIC", "-shared", "-o", lib, "Consumer.c", "-L" + libdir, "-lleanshared", "-Wl,-rpath," + libdir},
	} {
		cmd := tc.Command(ctx, args[0], args[1:]...)
		cmd.Dir = dir
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("%s: %v\n%s", args[0], err, out)
		}
	}

	cmd := exec.CommandContext(ctx, os.Args[0], "-test.run=^TestConsumerLiveNative$", "-test.v")
	cmd.Env = append(tc.Command(ctx, "lean").Env, "GOLEAN_CONSUMER_NATIVE_LIB="+lib)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("native consumer subprocess failed: %v\n%s", err, out)
	}
}

func runNativeChecksInProcess(t *testing.T, libPath string) {
	t.Helper()
	if err := lean.Load(""); err != nil {
		t.Fatal(err)
	}
	lib, err := lean.Open(libPath)
	if err != nil {
		t.Fatal(err)
	}
	var (
		addFn     func(uint64, uint64) uint64
		makeMulFn func(lean.Object) lean.Object
		mapNatFn  func(lean.Object, lean.Object) lean.Object
		runIOFn   func(lean.Object, lean.Object) lean.Object
	)
	for _, spec := range []struct {
		ptr  any
		name string
	}{
		{&addFn, "consumer_add"},
		{&makeMulFn, "consumer_make_mul"},
		{&mapNatFn, "consumer_map_nat"},
		{&runIOFn, "consumer_run_io"},
	} {
		if err := lib.Func(spec.ptr, spec.name); err != nil {
			t.Fatal(err)
		}
	}
	if err := lean.Initialize(lean.Module{Library: lib, Name: "Consumer"}); err != nil {
		t.Fatal(err)
	}
	if err := lean.Initialize(lean.Module{Library: lib, Name: "Consumer"}); !errors.Is(err, lean.ErrInitialized) {
		t.Fatalf("second Initialize = %v, want ErrInitialized", err)
	}

	if got := addFn(19, 23); got != 42 {
		t.Fatalf("consumer_add(19, 23) = %d, want 42", got)
	}

	// BigInt Nat/Int round-trip.
	bigNat := new(big.Int).Lsh(big.NewInt(1), 80)
	natObj, err := lean.NewNat(bigNat)
	if err != nil {
		t.Fatal(err)
	}
	gotNat, err := lean.Nat(natObj)
	lean.Dec(natObj)
	if err != nil || gotNat.Cmp(bigNat) != 0 {
		t.Fatalf("Nat round-trip = (%v, %v), want %v", gotNat, err, bigNat)
	}
	negInt := new(big.Int).Neg(bigNat)
	intObj, err := lean.NewInt(negInt)
	if err != nil {
		t.Fatal(err)
	}
	gotInt, err := lean.Int(intObj)
	lean.Dec(intObj)
	if err != nil || gotInt.Cmp(negInt) != 0 {
		t.Fatalf("Int round-trip = (%v, %v), want %v", gotInt, err, negInt)
	}

	// Closure.Call.
	rawClo, err := lean.IOResult(makeMulFn(lean.Box(6)))
	if err != nil {
		t.Fatal(err)
	}
	defer lean.Dec(rawClo)
	clo, err := lean.WrapClosure(rawClo)
	if err != nil {
		t.Fatal(err)
	}
	defer clo.Close()
	prod, err := clo.Call(lean.Box(7))
	if err != nil || lean.Unbox(prod) != 42 {
		t.Fatalf("closure Call(7) = (%d, %v)", lean.Unbox(prod), err)
	}

	// Pure Callback in List.map.
	cb, err := lean.NewCallback(func(args ...lean.Object) (lean.Object, error) {
		return lean.Box(lean.Unbox(args[0]) + 10), nil
	}, 1)
	if err != nil {
		t.Fatal(err)
	}
	defer cb.Close()
	cbObj, err := cb.Closure()
	if err != nil {
		t.Fatal(err)
	}
	xs := lean.Box(0)
	for i := uint64(3); i >= 1; i-- {
		node, err := liblean.AllocCtor(1, 2, 0)
		if err != nil {
			lean.Dec(xs)
			lean.Dec(cbObj)
			t.Fatal(err)
		}
		liblean.CtorSet(node, 0, lean.Box(i))
		liblean.CtorSet(node, 1, xs)
		xs = node
	}
	mapped := mapNatFn(cbObj, xs)
	defer lean.Dec(mapped)
	var vals []uint64
	for cur := mapped; !lean.IsScalar(cur) && lean.Tag(cur) == 1; cur = lean.Field(cur, 1) {
		vals = append(vals, lean.Unbox(lean.Field(cur, 0)))
	}
	if !slices.Equal(vals, []uint64{11, 12, 13}) {
		t.Fatalf("consumer_map_nat = %v, want [11 12 13]", vals)
	}

	// IO Callback error propagation.
	ioCB, err := lean.NewIOCallback(func(args ...lean.Object) (lean.Object, error) {
		if lean.Unbox(args[0]) == 0 {
			return 0, errors.New("zero blocked")
		}
		return lean.Box(99), nil
	}, 1)
	if err != nil {
		t.Fatal(err)
	}
	defer ioCB.Close()
	ioObj, err := ioCB.Closure()
	if err != nil {
		t.Fatal(err)
	}
	msgObj, err := lean.IOResult(runIOFn(ioObj, lean.Box(0)))
	if err != nil {
		t.Fatal(err)
	}
	defer lean.Dec(msgObj)
	if got := lean.String(msgObj); !strings.Contains(got, "err:") || !strings.Contains(got, "zero blocked") {
		t.Fatalf("consumer_run_io(0) = %q", got)
	}
}

func mustNatLit(t *testing.T, s string) *expr.Lit {
	t.Helper()
	l, err := expr.NatLit(s)
	if err != nil {
		t.Fatal(err)
	}
	return l
}
