package proof

import (
	"errors"
	"os"
	"path/filepath"
	"testing"

	"github.com/tmc/golean/internal/proofworker"
)

func TestDeclarationResponse(t *testing.T) {
	s := new(Session)
	malformed := &wireDeclResp{Name: []proofworker.Component{{Numeric: true, Text: "x"}}}
	if _, err := s.handleDeclResponse(&wireDeclResp{OK: true, Info: malformed}, AxiomPolicy{}); err == nil {
		t.Fatal("accepted malformed declaration")
	}
	for _, tc := range []struct {
		resp wireDeclResp
		want error
	}{
		{wireDeclResp{OK: true, Axioms: []string{"custom"}, Info: &wireDeclResp{}}, ErrPolicyViolation},
		{wireDeclResp{OK: true, Info: &wireDeclResp{Axioms: []string{"sorryAx"}}}, ErrHasSorry},
		{wireDeclResp{Code: "policy_violation"}, ErrPolicyViolation},
	} {
		if _, err := s.handleDeclResponse(&tc.resp, AxiomPolicy{}); !errors.Is(err, tc.want) {
			t.Errorf("got %v, want %v", err, tc.want)
		}
	}
}

func TestBatchDiscardsChangedInputs(t *testing.T) {
	ctx := t.Context()
	dir := t.TempDir()
	path := filepath.Join(dir, "Demo.ir")
	write := func(content string) {
		t.Helper()
		if err := os.WriteFile(path, []byte(content), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("before")
	mods, build, src, err := proofworker.Snapshot(ctx, dir, []string{"Demo"})
	if err != nil {
		t.Fatal(err)
	}
	s := &Session{root: dir, binding: Binding{Modules: mods, BuildSHA256: build, SourcesSHA256: src}}
	if err := s.checkFreshnessLocked(ctx); err != nil {
		t.Fatal(err)
	}
	n := 0
	results, err := s.checkBatchLocked(ctx, make([]ProofRequest, 2), func(ProofRequest) (*ProofResult, error) {
		n++
		if n == 2 {
			write("after!")
		}
		return &ProofResult{Proved: true}, nil
	})
	if n != 2 || results != nil || !errors.Is(err, ErrInputsChanged) || !s.invalidated {
		t.Fatalf("checked %d: %v, %v, invalidated %v", n, results, err, s.invalidated)
	}
}
