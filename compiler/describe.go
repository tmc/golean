// Package compiler describes Lean exports and their compiler IR.
// Importing modules runs initializers. Use only trusted projects.
package compiler

import (
	"context"
	"crypto/rand"
	"crypto/sha256"
	_ "embed"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

//go:embed driver.lean
var driver []byte

// DriverHash identifies the Lean source used to describe a module.
func DriverHash() [32]byte { return sha256.Sum256(driver) }

// Describe imports the already built module root in dir. Its experimental
// JSON output includes signatures, layouts, compiler IR and proof metadata.
// Callers must apply their own trust and translation policies.
func Describe(ctx context.Context, t toolchain.Toolchain, dir, root string) (json.RawMessage, error) {
	tmp, err := os.MkdirTemp("", "golean-driver-")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(tmp)
	path := filepath.Join(tmp, "driver.lean")
	if err := os.WriteFile(path, driver, 0600); err != nil {
		return nil, err
	}
	nonce := rand.Text()
	cmd := lake.Command(ctx, t, dir, "env", "lean", "--run", path, root)
	cmd.Stdin = strings.NewReader(nonce + "\n")
	out, err := cmd.CombinedOutput()
	if err != nil {
		return nil, fmt.Errorf("Lean driver: %w\n%s", err, out)
	}
	return description(string(out), nonce)
}

func description(out, nonce string) (json.RawMessage, error) {
	var data json.RawMessage
	for line := range strings.SplitSeq(out, "\n") {
		s, ok := strings.CutPrefix(line, "lean2go "+nonce+" ")
		if !ok {
			continue
		}
		if data != nil {
			return nil, errors.New("duplicate Lean description")
		}
		if !strings.HasPrefix(s, "{") || !json.Valid([]byte(s)) {
			return nil, errors.New("invalid Lean description")
		}
		data = json.RawMessage(s)
	}
	if data == nil {
		return nil, errors.New("missing Lean description")
	}
	return data, nil
}
