package main

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"strings"
	"time"

	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/internal/leanprobe"
	"github.com/tmc/golean/internal/leanquery"
	"github.com/tmc/golean/internal/proofworker"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/liblean"
	"github.com/tmc/golean/toolchain"
)

func doctor(ctx context.Context, args []string) error {
	if len(args) > 2 || len(args) == 2 && args[1] != "native" {
		return fmt.Errorf("%s", usage)
	}
	ctx, cancel := context.WithTimeout(ctx, 5*time.Minute)
	defer cancel()
	dir := "."
	if len(args) > 0 {
		dir = args[0]
	}
	root, err := toolchain.Find(dir)
	if err != nil {
		return err
	}
	selectToolchain := toolchain.Subprocess
	if len(args) == 2 {
		selectToolchain = toolchain.Project
	}
	tc, err := selectToolchain(ctx, root)
	if err != nil {
		return fmt.Errorf("%s: %w", root, err)
	}
	p := tc.Profile
	report := map[string]any{"project": root, "installation": tc.Root, "profile": p, "bindings": liblean.HeaderRelease, "driver_sha256": fmt.Sprintf("%x", compiler.DriverHash()), "inspection": "not run", "proof_export": "not run", "native": "not loaded"}
	var failed error
	if err := lake.Check(ctx, tc, root); err != nil {
		report["lake"] = err.Error()
		failed = err
	} else {
		report["lake"] = "revision matched"
	}
	cmd := tc.Command(ctx, "lean", "--stdin")
	cmd.Dir = root
	cmd.Stdin = strings.NewReader("example : True := by trivial\n")
	if err := cmd.Run(); err != nil {
		report["elaboration"] = err.Error()
		failed = err
	} else {
		report["elaboration"] = "core example checked"
	}
	reviewed := tc.ReviewedRevision()
	report["reviewed_revision"] = reviewed
	if !reviewed {
		record := func(name string, err error) {
			if err != nil {
				report[name] = err.Error()
				failed = err
				return
			}
			report[name] = "elaborated"
		}
		record("environment_worker", leanprobe.Require(ctx, tc, "environment", []byte(leanquery.Prelude+leanquery.Query)))
		record("proof_worker", proofworker.Probe(ctx, tc))
	}
	path := tc.RuntimePath()
	report["runtime"] = path
	sum, err := tc.CheckRuntime()
	if sum != "" {
		report["runtime_sha256"] = sum
	}
	if p.Release != liblean.HeaderRelease || p.Revision != liblean.HeaderCommit || (len(args) == 2 && p.Headers["lean/lean.h"] != liblean.HeaderSHA256) {
		err = fmt.Errorf("project uses %s, bindings require %s; rebuild bindings or use a subprocess", p.Release, liblean.HeaderRelease)
	}
	if err == nil && len(args) == 2 {
		if failed != nil {
			err = fmt.Errorf("project checks failed: %w", failed)
		} else {
			err = liblean.Load(path)
		}
		if err == nil {
			report["native"] = "loaded, no project code called"
		}
	}
	if err != nil {
		report["native"] = err.Error()
		if len(args) == 2 {
			failed = err
		}
	}
	if err := json.NewEncoder(os.Stdout).Encode(report); err != nil {
		return err
	}
	return failed
}
