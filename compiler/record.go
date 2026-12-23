package compiler

import (
	"context"
	"encoding/json"
	"fmt"

	"github.com/tmc/golean/toolchain"
)

// Record preserves the original driver response, including unfamiliar fields.
// It is an inspection artifact. It does not certify the source or any proof.
type Record struct {
	Schema  int               `json:"schema"`
	Root    string            `json:"root"`
	Profile toolchain.Profile `json:"profile"`
	Driver  string            `json:"driver_sha256"`
	Raw     json.RawMessage   `json:"description"`
}

// Inspect records the compiler inputs and the output of Describe.
func Inspect(ctx context.Context, t toolchain.Toolchain, dir, root string) (*Record, error) {
	raw, err := Describe(ctx, t, dir, root)
	if err != nil {
		return nil, err
	}
	return &Record{1, root, t.Profile, fmt.Sprintf("%x", DriverHash()), raw}, nil
}

// Decode reads the typed IR and rejects unknown instruction and layout tags.
// Callers comparing saved records must check the profile and driver identity.
func (r Record) Decode() (*Description, error) {
	if r.Schema != 1 {
		return nil, fmt.Errorf("unsupported compiler schema %d", r.Schema)
	}
	var d Description
	if err := json.Unmarshal(r.Raw, &d); err != nil {
		return nil, fmt.Errorf("%s (%s): %w", r.Root, r.Profile.Release, err)
	}
	if r.Root == "" || r.Root != d.Root || d.Modules == nil || d.Exports == nil || d.Decls == nil || d.Types == nil || d.Policy == nil || d.Axioms == nil || d.Missing == nil || d.Theorems == nil {
		return nil, fmt.Errorf("incomplete or mismatched description for %q", r.Root)
	}
	return &d, nil
}
