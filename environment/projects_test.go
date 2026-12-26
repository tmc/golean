package environment

import (
	"os"
	"slices"
	"testing"
)

// TestProjects runs against built, trusted Lake projects. These are
// observations of specific examples, not a policy for accepting proofs.
func TestProjects(t *testing.T) {
	for _, test := range []struct {
		env, module   string
		names, axioms []string
	}{
		{
			"GOLEAN_TEST_SC", "SC.Hierarchy",
			[]string{"SC.commonPrefix_self", "SC.commonPrefix_comm"},
			[]string{"propext"},
		},
		{
			"GOLEAN_TEST_VRF", "Proofs.RFC9381",
			[]string{"Gen.RFC9381.completeness_api", "Gen.RFC9381.completeness"},
			[]string{
				"Classical.choice", "Edwards25519.E.add_assoc", "Edwards25519.E.add_comm",
				"Edwards25519.E.add_neg", "Edwards25519.E.add_zero", "Edwards25519.E.dec_enc",
				"Edwards25519.E.enc_size", "Edwards25519.E.nsmul_ell_B", "Edwards25519.E.nsmul_order",
				"Edwards25519.Scalar.dec_iff", "Edwards25519.Scalar.enc_size", "Quot.sound", "propext",
			},
		},
		{
			"GOLEAN_TEST_MLS", "MLSProof.SecretTree",
			[]string{"MLS.SecretTree.receive_once", "MLS.SecretTree.key_win"},
			[]string{"Quot.sound", "propext"},
		},
	} {
		t.Run(test.module, func(t *testing.T) {
			dir := os.Getenv(test.env)
			if dir == "" {
				t.Skipf("set %s to the Lake project root", test.env)
			}
			rows, err := Summarize(t.Context(), dir, test.module, test.names...)
			if err != nil {
				t.Fatal(err)
			}
			for i, row := range rows {
				if row.Module != test.module || row.Name != test.names[i] || row.Kind != "theorem" || !slices.Equal(row.Axioms, test.axioms) {
					t.Errorf("unexpected summary for %s: %+v", test.names[i], row)
				}
			}
		})
	}
}
