// Package compiler describes Lean exports and their compiler IR.
// The driver imports without loading extensions. Lake still requires a trusted project.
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
	"time"

	"github.com/tmc/golean/internal/leanprobe"
	"github.com/tmc/golean/internal/leanquery"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
	"github.com/tmc/golean/worker"
)

//go:embed driver.lean
var compilerSource string

var common = leanquery.Prelude + compilerSource

//go:embed inspect.lean
var inspection string

//go:embed translate.lean
var translation string

var driver = []byte(common + inspection)

// TranslationDriver returns the Lean 4.29.1 driver for lean2go.
// Run lean --run DRIVER PATH ROOT with the toolchain alone on the
// search path and Lake's LEAN_PATH in the first argument.
// Supply a fresh nonce on stdin. The driver includes possible csimp
// dependencies in export axioms and declines native reductions.
func TranslationDriver() string { return common + translation }

// DriverHash identifies the Lean source used to describe a module.
func DriverHash() [32]byte { return sha256.Sum256(driver) }

// Describe imports the already built module root in dir. Its experimental
// JSON output includes signatures, layouts, compiler IR and proof metadata.
// Callers must apply their own trust and translation policies.
func Describe(ctx context.Context, t toolchain.Toolchain, dir, root string) (json.RawMessage, error) {
	if err := leanprobe.Require(ctx, t, "compiler", driver); err != nil {
		return nil, err
	}
	if !t.ReviewedRevision() {
		if err := lake.Check(ctx, t, dir); err != nil {
			return nil, err
		}
	}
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
	cmd.Env = append(cmd.Env, "LEAN_ABORT_ON_PANIC=1")
	ctx, cancel := context.WithTimeout(ctx, 5*time.Minute)
	defer cancel()
	out, err := worker.Run(ctx, cmd, []byte(nonce+"\n"), 64<<20)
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

//go:embed ir.go
var irSource []byte

//go:embed record.go
var recordSource []byte

//go:embed describe.go
var describeSource []byte

// InspectorHash covers the Lean driver and Go inspection and decoding code.
func InspectorHash() [32]byte {
	return sha256.Sum256([]byte(fmt.Sprintf("%x:%x:%x:%x", DriverHash(), sha256.Sum256(irSource), sha256.Sum256(recordSource), sha256.Sum256(describeSource))))
}
