package main

import (
	"context"
	"crypto/sha256"
	"embed"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"time"

	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/liblean"
	"github.com/tmc/golean/toolchain"
)

//go:embed runtime-*.sha256
var runtimes embed.FS

func doctor(ctx context.Context, args []string) error {
	if len(args) > 2 || len(args) == 2 && args[1] != "native" {
		return fmt.Errorf("%s", usage)
	}
	ctx, cancel := context.WithTimeout(ctx, time.Minute)
	defer cancel()
	dir := "."
	if len(args) > 0 {
		dir = args[0]
	}
	root, err := toolchain.Find(dir)
	if err != nil {
		return err
	}
	tc, err := toolchain.Project(ctx, root)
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
	path := filepath.Join(tc.Root, "lib", "lean", "libleanshared.dylib")
	report["runtime"] = path
	sum, err := runtimeDigest(path)
	if err == nil {
		report["runtime_sha256"] = sum
	}
	if err == nil && (p.Release != liblean.HeaderRelease || p.Revision != liblean.HeaderCommit || p.Headers["lean/lean.h"] != liblean.HeaderSHA256) {
		err = fmt.Errorf("project uses %s, bindings require %s; rebuild bindings or use a subprocess", p.Release, liblean.HeaderRelease)
	}
	if err == nil && len(args) == 2 {
		if failed != nil {
			err = fmt.Errorf("project checks failed: %w", failed)
		} else if err = checkRuntime(p, sum); err == nil {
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

func runtimeDigest(path string) (string, error) {
	f, err := os.Open(path)
	if err != nil {
		return "", err
	}
	defer f.Close()
	h := sha256.New()
	if _, err := io.Copy(h, f); err != nil {
		return "", err
	}
	return fmt.Sprintf("%x", h.Sum(nil)), nil
}

func checkRuntime(p toolchain.Profile, sum string) error {
	name := "runtime-" + p.Release + "-" + p.Platform + ".sha256"
	b, err := runtimes.ReadFile(name)
	if err != nil {
		return fmt.Errorf("unqualified runtime: %w", err)
	}
	if strings.TrimSpace(string(b)) != sum {
		return fmt.Errorf("runtime differs from %s: observed %s", name, sum)
	}
	return nil
}
