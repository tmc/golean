package proof

import (
	"errors"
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
