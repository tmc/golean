package environment

import (
	"slices"
	"testing"
)

func TestAxiomPolicy(t *testing.T) {
	core := CoreAxiomPolicy()
	tests := []struct {
		name    string
		policy  AxiomPolicy
		axioms  []string
		wantBad []string
	}{
		{"core_ok", core, []string{"propext", "Classical.choice", "Quot.sound"}, nil},
		{"empty_ok", core, nil, nil},
		{"sorry_rejected", core, []string{"propext", "sorryAx"}, []string{"sorryAx"}},
		{"sorry_never_allowed_even_custom", AxiomPolicy{AllowCore: true, AllowCompiler: true, AllowCustom: []string{"sorryAx"}}, []string{"sorryAx"}, []string{"sorryAx"}},
		{"compiler_rejected_by_core", core, []string{"Lean.ofReduceBool", "Lean.trustCompiler", "Foo._native.bv_decide.ax_0"}, []string{"Foo._native.bv_decide.ax_0", "Lean.ofReduceBool", "Lean.trustCompiler"}},
		{"compiler_allowed", AxiomPolicy{AllowCore: true, AllowCompiler: true}, []string{"propext", "Lean.ofReduceBool", "Foo._native.ax"}, nil},
		{"custom_allowlist", AxiomPolicy{AllowCore: true, AllowCustom: []string{"Foreign.ax1"}}, []string{"propext", "Foreign.ax1", "Foreign.ax2"}, []string{"Foreign.ax2"}},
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
