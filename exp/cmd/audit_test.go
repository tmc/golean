package cmd_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"testing"
	"time"

	"rsc.io/script"
	"rsc.io/script/scripttest"
)

func TestAuditExit(t *testing.T) {
	release := os.Getenv("GOLEAN_TEST_RELEASE")
	if release == "" {
		t.Skip("set GOLEAN_TEST_RELEASE")
	}
	dir := t.TempDir()
	cmd := exec.Command("go", "build", "-o", dir, "./leanvet", "./goleanvet")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	e := script.NewEngine()
	e.Cmds = scripttest.DefaultCmds()
	e.Conds = scripttest.DefaultConds()
	for _, name := range []string{"leanvet", "goleanvet"} {
		e.Cmds[name] = script.Program(filepath.Join(dir, name), nil, time.Second)
	}
	env := []string{"HOME=" + os.Getenv("HOME"), "PATH=" + os.Getenv("PATH"), "ELAN_HOME=" + os.Getenv("ELAN_HOME"), "RELEASE=" + release}
	scripttest.Test(t, t.Context(), e, env, "testdata/*.txt")
}
