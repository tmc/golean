package main

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"rsc.io/script"
	"rsc.io/script/scripttest"
)

func TestScript(t *testing.T) {
	dir := t.TempDir()
	cmd := exec.Command("go", "build", "-o", filepath.Join(dir, "golean"), ".")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("build: %v\n%s", err, out)
	}
	e := script.NewEngine()
	e.Cmds = scripttest.DefaultCmds()
	e.Conds = scripttest.DefaultConds()
	e.Cmds["golean"] = script.Program(filepath.Join(dir, "golean"), nil, time.Second)
	// An installed but broken toolchain must fail the subsequent check.
	e.Conds["lean"] = script.PrefixCondition("Lean release installed in elan", func(s *script.State, release string) (bool, error) {
		home, _ := s.LookupEnv("ELAN_HOME")
		if home == "" {
			user, _ := s.LookupEnv("HOME")
			home = filepath.Join(user, ".elan")
		}
		_, err := os.Lstat(filepath.Join(home, "toolchains", "leanprover--lean4---"+release))
		if os.IsNotExist(err) {
			return false, nil
		}
		return err == nil, err
	})
	env := []string{"HOME=" + os.Getenv("HOME"), "PATH=" + os.Getenv("PATH"), "ELAN_HOME=" + os.Getenv("ELAN_HOME")}
	scripttest.Test(t, t.Context(), e, env, "testdata/*.txt")
}

func TestRunQualifyDispatch(t *testing.T) {
	if err := run(t.Context(), nil); err == nil || !strings.Contains(err.Error(), "golean qualify") {
		t.Fatalf("usage error = %v, want golean qualify", err)
	}
	if err := run(t.Context(), []string{"qualify", "-releases", "nightly"}); err == nil || !strings.Contains(err.Error(), "invalid release") {
		t.Fatalf("run(qualify) = %v, want invalid release error", err)
	}
}
