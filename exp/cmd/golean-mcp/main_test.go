package main

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/tmc/golean/exp/internal/mcp"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

func TestCLI_RefusesMissingRoot(t *testing.T) {
	var stdout, stderr bytes.Buffer
	err := run(t.Context(), nil, io.NopCloser(strings.NewReader("")), testOutput{&stdout, nil}, &stderr)
	if err == nil {
		t.Fatal("expected error when -root is omitted")
	}
	if stdout.Len() != 0 {
		t.Fatalf("stdout must stay empty on startup error, got %q", stdout.String())
	}
}

func TestCLI_SubprocessStdioRoundTrip(t *testing.T) {
	if os.Getenv("GOLEAN_TEST_RELEASE") != "v4.37.1" {
		t.Skip("set GOLEAN_TEST_RELEASE=v4.37.1")
	}

	ctx := t.Context()

	// Build a local Lean 4.37.1 fixture in t.TempDir().
	root := t.TempDir()
	files := map[string]string{
		"lean-toolchain": "leanprover/lean4:v4.37.1\n",
		"lakefile.toml":  "name = \"demo\"\n[[lean_lib]]\nname = \"Demo\"\n",
		"Demo.lean":      "theorem demoComm (a b : Nat) : a + b = b + a := by omega\n",
	}
	for name, content := range files {
		if err := os.WriteFile(filepath.Join(root, name), []byte(content), 0600); err != nil {
			t.Fatalf("write %s: %v", name, err)
		}
	}
	tc, err := toolchain.Subprocess(ctx, root)
	if err != nil {
		t.Fatalf("Lean v4.37.1 not available: %v", err)
	}
	if res, err := lake.Build(ctx, tc, root, lake.BuildOptions{}, "Demo"); err != nil {
		t.Fatalf("lake build: %v %+v", err, res)
	}

	// Build the actual golean-mcp binary into a temporary directory.
	binDir := t.TempDir()
	bin := filepath.Join(binDir, "golean-mcp")
	buildCmd := exec.CommandContext(ctx, "go", "build", "-o", bin, ".")
	buildCmd.Env = append(os.Environ(), "GOWORK=off")
	if out, err := buildCmd.CombinedOutput(); err != nil {
		t.Fatalf("go build golean-mcp: %v\n%s", err, out)
	}

	// Verify missing -root exits non-zero with empty stdout.
	badCmd := exec.CommandContext(ctx, bin)
	var badOut, badErr bytes.Buffer
	badCmd.Stdout = &badOut
	badCmd.Stderr = &badErr
	if err := badCmd.Run(); err == nil {
		t.Fatal("expected golean-mcp without -root to exit non-zero")
	}
	if badOut.Len() != 0 || !strings.Contains(badErr.String(), "-root") {
		t.Fatalf("unexpected missing -root output: stdout=%q stderr=%q", badOut.String(), badErr.String())
	}

	// Spawn real golean-mcp subprocess over stdin/stdout pipes.
	cmd := exec.CommandContext(ctx, bin, "-root", root, "-use-cache")
	stdin, err := cmd.StdinPipe()
	if err != nil {
		t.Fatal(err)
	}
	stdout, err := cmd.StdoutPipe()
	if err != nil {
		t.Fatal(err)
	}
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	if err := cmd.Start(); err != nil {
		t.Fatalf("start golean-mcp: %v", err)
	}

	reader := bufio.NewReader(stdout)
	seq := 0
	send := func(method string, params any) mcp.Response {
		t.Helper()
		seq++
		req := map[string]any{"jsonrpc": "2.0", "id": seq, "method": method}
		if params != nil {
			req["params"] = params
		}
		b, _ := json.Marshal(req)
		if _, err := stdin.Write(append(b, '\n')); err != nil {
			t.Fatalf("write %s: %v", method, err)
		}
		line, err := reader.ReadBytes('\n')
		if err != nil {
			t.Fatalf("read %s (stderr=%q): %v", method, stderr.String(), err)
		}
		var resp mcp.Response
		if err := json.Unmarshal(line, &resp); err != nil {
			t.Fatalf("unmarshal %s (%q): %v", method, string(line), err)
		}
		return resp
	}
	callTool := func(name string, args map[string]any) (mcp.CallToolResult, map[string]any) {
		t.Helper()
		resp := send("tools/call", map[string]any{"name": name, "arguments": args})
		if resp.Error != nil {
			t.Fatalf("tools/call %s RPC error: %+v", name, resp.Error)
		}
		raw, _ := json.Marshal(resp.Result)
		var res mcp.CallToolResult
		if err := json.Unmarshal(raw, &res); err != nil {
			t.Fatal(err)
		}
		var payload map[string]any
		if err := json.Unmarshal([]byte(res.Content[0].Text), &payload); err != nil {
			t.Fatal(err)
		}
		return res, payload
	}

	// 1. initialize + initialized + tools/list
	initResp := send("initialize", map[string]any{"protocolVersion": "2025-03-26"})
	if initResp.Error != nil {
		t.Fatalf("initialize: %+v", initResp.Error)
	}
	if _, err := stdin.Write([]byte(`{"jsonrpc":"2.0","method":"notifications/initialized"}` + "\n")); err != nil {
		t.Fatal(err)
	}
	listResp := send("tools/list", nil)
	if listResp.Error != nil {
		t.Fatalf("tools/list: %+v", listResp.Error)
	}

	// 2. lean_check (advisory editor evidence)
	chkRes, chkPayload := callTool("lean_check", map[string]any{
		"file": "Demo.lean",
		"text": "theorem demoComm (a b : Nat) : a + b = b + a := by omega\n",
	})
	if chkRes.IsError || chkPayload["evidence_kind"] != "editor" || chkPayload["kernel_verified"] != false {
		t.Fatalf("lean_check mismatch: %+v", chkPayload)
	}

	// 3. lean_goals -> lean_fork -> lean_try -> lean_verify -> lean_release -> stale rejected
	gRes, gPayload := callTool("lean_goals", map[string]any{
		"modules":   []string{"Demo"},
		"statement": "∀ (a b : Nat), a + b = b + a",
	})
	if gRes.IsError || gPayload["evidence_kind"] != "tactic_provisional" {
		t.Fatalf("lean_goals failed: %+v", gPayload)
	}
	rootID := gPayload["state_id"].(string)

	fRes, fPayload := callTool("lean_fork", map[string]any{"state_id": rootID})
	if fRes.IsError {
		t.Fatalf("lean_fork failed: %+v", fPayload)
	}
	forkID := fPayload["state_id"].(string)

	tRes, tPayload := callTool("lean_try", map[string]any{
		"state_id": forkID,
		"tactics":  []string{"intro a b", "intro a b; exact demoComm a b"},
	})
	if tRes.IsError {
		t.Fatalf("lean_try failed: %+v", tPayload)
	}
	steps := tPayload["steps"].([]any)
	closedID := steps[1].(map[string]any)["state_id"].(string)

	vRes, vPayload := callTool("lean_verify", map[string]any{"state_id": closedID})
	if vRes.IsError || vPayload["evidence_kind"] != "kernel_verified" || vPayload["verified"] != true {
		t.Fatalf("lean_verify failed: %+v", vPayload)
	}

	// 4. lean_challenge
	cRes, cPayload := callTool("lean_challenge", map[string]any{"kind": "paired_controls"})
	if cRes.IsError || cPayload["evidence_kind"] != "challenge" || cPayload["all_passed"] != true {
		t.Fatalf("lean_challenge failed: %+v", cPayload)
	}

	// 5. lean_release + stale rejection
	rRes, _ := callTool("lean_release", map[string]any{"state_ids": []string{rootID, forkID, closedID}})
	if rRes.IsError {
		t.Fatal("lean_release failed")
	}
	staleRes, _ := callTool("lean_goals", map[string]any{"state_id": rootID})
	if !staleRes.IsError {
		t.Fatal("expected stale handle error after lean_release")
	}

	// Close stdin -> subprocess must exit cleanly with status 0.
	_ = stdin.Close()
	if err := cmd.Wait(); err != nil {
		t.Fatalf("golean-mcp exited with error: %v (stderr=%q)", err, stderr.String())
	}
}

type testOutput struct {
	io.Writer
	err error
}

func (w testOutput) Close() error { return w.err }

type waitingReader struct {
	*io.PipeReader
	started chan struct{}
}

func (r waitingReader) Read(p []byte) (int, error) {
	close(r.started)
	return r.PipeReader.Read(p)
}

func TestCancelBlockedInput(t *testing.T) {
	root := t.TempDir()
	r, w := io.Pipe()
	defer w.Close()
	in := waitingReader{r, make(chan struct{})}
	ctx, cancel := context.WithCancel(t.Context())
	defer cancel()
	want := errors.New("close output")
	done := make(chan error, 1)
	go func() { done <- run(ctx, []string{"-root", root}, in, testOutput{io.Discard, want}, io.Discard) }()
	select {
	case <-in.started:
	case <-time.After(2 * time.Second):
		t.Fatal("server did not read")
	}
	cancel()
	select {
	case err := <-done:
		if !errors.Is(err, want) || errors.Is(err, io.ErrClosedPipe) {
			t.Fatalf("shutdown: %v", err)
		}
	case <-time.After(2 * time.Second):
		t.Fatal("server did not stop")
	}
}
