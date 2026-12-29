package environment

import (
	"context"
	"fmt"

	"github.com/tmc/golean/internal/buildinput"
	"github.com/tmc/golean/toolchain"
)

func buildDigest(ctx context.Context, root string) ([32]byte, error) {
	sum, _, err := buildinput.Snapshot(ctx, root)
	return sum, err
}

// Provenance identifies the inputs to a declaration query. Root is the
// module imported by the query, which may differ from the defining module.
// BuildSHA256 covers project-local build artifacts and Lake configuration.
// External dependencies and native plugins must be tracked separately.
// QuerySHA256 identifies the Lean script. These are observations, not
// evidence of kernel replay or acceptance by a caller's axiom policy.
type Provenance struct {
	Toolchain   toolchain.Identity `json:"toolchain"`
	Root        string             `json:"root"`
	BuildSHA256 string             `json:"buildSHA256"`
	QuerySHA256 string             `json:"querySHA256"`
}

// finishQuery checks both ends of the query before attaching the digest.
// Callers must serialize rebuilds with inspection. A before-and-after
// comparison cannot detect a change that was reverted while Lean ran.
func finishQuery(ctx context.Context, tc toolchain.Toolchain, root, module string, before [32]byte, out any) error {
	after, err := buildDigest(ctx, root)
	if err != nil {
		return err
	}
	if before != after {
		return fmt.Errorf("project inputs changed during inspection")
	}
	p := Provenance{Toolchain: tc.Identity(), Root: module, BuildSHA256: fmt.Sprintf("%x", before), QuerySHA256: fmt.Sprintf("%x", QueryHash())}
	switch v := out.(type) {
	case *Declaration:
		v.Provenance = p
	case *[]Summary:
		for i := range *v {
			(*v)[i].Provenance = p
		}
	case *[]Inspection:
		for i := range *v {
			(*v)[i].Provenance = p
		}
	}
	return nil
}
