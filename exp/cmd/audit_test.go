package cmd_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"testing"
	"time"

	"rsc.io/script"
	"rsc.io/script/scripttest"

	"github.com/tmc/golean/toolchain"
)

func TestAuditExit(t *testing.T) {
	release := os.Getenv("GOLEAN_TEST_RELEASE")
	if release == "" {
		t.Skip("set GOLEAN_TEST_RELEASE")
	}
	dir := t.TempDir()
	cmd := exec.Command("go", "build", "-o", dir, "./leanvet", "./goleanvet", "./leanindex", "./verify")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("%v: %s", err, out)
	}
	// Use the verified executable even when the Elan shim is absent from PATH.
	if err := os.WriteFile(filepath.Join(dir, "lean-toolchain"), []byte("leanprover/lean4:"+release+"\n"), 0600); err != nil {
		t.Fatal(err)
	}
	tc, err := toolchain.Subprocess(t.Context(), dir)
	if err != nil {
		t.Fatal(err)
	}
	lake, err := tc.ToolPath("lake")
	if err != nil {
		t.Fatal(err)
	}
	e := script.NewEngine()
	e.Cmds = scripttest.DefaultCmds()
	e.Conds = scripttest.DefaultConds()
	e.Cmds["lake"] = script.Program(lake, nil, time.Second)
	for _, name := range []string{"leanvet", "goleanvet", "leanindex", "verify"} {
		e.Cmds[name] = script.Program(filepath.Join(dir, name), nil, time.Second)
	}
	elan := os.Getenv("ELAN_HOME")
	if elan == "" {
		elan = filepath.Join(os.Getenv("HOME"), ".elan")
	}
	env := []string{"HOME=" + os.Getenv("HOME"), "PATH=" + os.Getenv("PATH"), "ELAN_HOME=" + elan, "RELEASE=" + release}
	scripttest.Test(t, t.Context(), e, env, "testdata/*.txt")
}
