package proof_test

import (
	"context"
	"errors"
	"os"
	"path/filepath"
	"testing"
	"time"

	"github.com/tmc/golean/proof"
)

// BenchmarkCheckProof measures steady-state proof checking including input
// validation. The extra artifact represents an unrelated compiled import.
func BenchmarkCheckProof(b *testing.B) {
	dir, _ := buildProofFixture(b, "v4.37.1")
	if err := os.WriteFile(filepath.Join(dir, "Extra.ir"), make([]byte, 8<<20), 0600); err != nil {
		b.Fatal(err)
	}
	s, err := proof.Open(b.Context(), dir, proof.OpenOptions{Modules: []string{"Demo"}, UseCache: true})
	if err != nil {
		b.Fatal(err)
	}
	defer s.Close()
	env := s.Root()
	prop, err := env.Elaborate(b.Context(), "∀ n : Nat, n + 0 = n")
	if err != nil {
		b.Fatal(err)
	}
	policy := proof.CoreAxiomPolicy()
	const n = 16
	b.Run("individual", func(b *testing.B) {
		for b.Loop() {
			for range n {
				r, err := env.CheckProof(b.Context(), prop, "simp", policy)
				if err != nil || !r.Proved {
					b.Fatalf("%+v: %v", r, err)
				}
			}
		}
		b.ReportMetric(float64(b.Elapsed())/float64(time.Millisecond)/float64(n*b.N), "ms/proof")
	})
	requests := make([]proof.ProofRequest, n)
	for i := range requests {
		requests[i] = proof.ProofRequest{Prop: prop, Proof: "simp"}
	}
	b.Run("batch", func(b *testing.B) {
		for b.Loop() {
			results, err := env.CheckProofs(b.Context(), requests, policy)
			if err != nil || len(results) != n {
				b.Fatalf("got %d results: %v", len(results), err)
			}
			for _, r := range results {
				if r.Err != nil || !r.Result.Proved {
					b.Fatal(r)
				}
			}
		}
		b.ReportMetric(float64(b.Elapsed())/float64(time.Millisecond)/float64(n*b.N), "ms/proof")
	})
}

func TestCheckProofs(t *testing.T) {
	dir, _ := buildProofFixture(t, "v4.37.1")
	ctx := t.Context()
	s, err := proof.Open(ctx, dir, proof.OpenOptions{Modules: []string{"Demo"}, UseCache: true})
	if err != nil {
		t.Fatal(err)
	}
	defer s.Close()
	env := s.Root()
	prop, err := env.Elaborate(ctx, "True")
	if err != nil {
		t.Fatal(err)
	}
	policy := proof.CoreAxiomPolicy()
	ev, err := s.Prove(ctx, "True", "trivial", policy)
	if err != nil || !ev.Verified || !ev.FreshProcessOK || !ev.KernelChecked || ev.StatementID != prop.StatementID {
		t.Fatalf("Prove: %+v, %v", ev, err)
	}
	if ev, err := s.Prove(ctx, "True", "exact Nat.zero", policy); !errors.Is(err, proof.ErrRejected) || ev.Verified {
		t.Fatalf("invalid proof: %+v, %v", ev, err)
	}
	requests := []proof.ProofRequest{{prop, "trivial"}, {prop, "exact customFact"}, {prop, "sorry"}, {prop, "exact Nat.zero"}, {prop, "trivial"}}
	results, err := env.CheckProofs(ctx, requests, policy)
	if err != nil || len(results) != len(requests) {
		t.Fatalf("got %d results: %v", len(results), err)
	}
	for i, want := range []error{nil, proof.ErrPolicyViolation, proof.ErrHasSorry, proof.ErrRejected, nil} {
		r := results[i]
		if !errors.Is(r.Err, want) || r.Result == nil || r.Result.Proved != (want == nil) || r.Result.StatementID != prop.StatementID {
			t.Errorf("check %d: %+v, %v; want %v", i, r.Result, r.Err, want)
		}
	}
	reject := func(ctx context.Context, want error) {
		t.Helper()
		if got, err := env.CheckProofs(ctx, requests, policy); got != nil || !errors.Is(err, want) {
			t.Fatalf("got %v, %v; want no results and %v", got, err, want)
		}
	}
	canceled, cancel := context.WithCancel(ctx)
	cancel()
	reject(canceled, context.Canceled)
	bad := *prop
	bad.StatementID = "wrong"
	requests[1].Prop = &bad
	reject(ctx, proof.ErrStaleHandle)
	requests[1].Prop = prop
	if err := os.WriteFile(filepath.Join(dir, "Extra.ir"), []byte("changed"), 0600); err != nil {
		t.Fatal(err)
	}
	reject(ctx, proof.ErrInputsChanged)
}
