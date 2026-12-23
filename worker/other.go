//go:build !unix

package worker

import "os/exec"

func isolate(cmd *exec.Cmd)   {}
func terminate(cmd *exec.Cmd) { _ = cmd.Process.Kill() }
