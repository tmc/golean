package mcp_test

import (
	"bufio"
	"bytes"
	"context"
	"encoding/json"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/tmc/golean/exp/internal/mcp"
	"github.com/tmc/golean/exp/synthesis"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

func buildLeanFixture(t *testing.T, release string) string {
	t.Helper()
	if os.Getenv("GOLEAN_TEST_RELEASE") != release {
		t.Skip("set GOLEAN_TEST_RELEASE=" + release)
	}
	ctx := t.Context()
	root := t.TempDir()
	files := map[string]string{
		"lean-toolchain": "leanprover/lean4:" + release + "\n",
		"lakefile.toml":  "name = \"demo\"\n[[lean_lib]]\nname = \"Base\"\n[[lean_lib]]\nname = \"Demo\"\n",
		"Base.lean": `axiom customFact : True
theorem baseComm (a b : Nat) : a + b = b + a := by omega
`,
		"Demo.lean": `import Base
theorem demoFact : True := customFact
theorem demoAddComm (a b : Nat) : a + b = b + a := baseComm a b
def double (n : Nat) : Nat := n + n
`,
	}
	for name, content := range files {
		if err := os.WriteFile(filepath.Join(root, name), []byte(content), 0600); err != nil {
			t.Fatalf("write %s: %v", name, err)
		}
	}
	tc, err := toolchain.Subprocess(ctx, root)
	if err != nil {
		t.Fatalf("Lean %s not available: %v", release, err)
	}
	if res, err := lake.Build(ctx, tc, root, lake.BuildOptions{}, "Demo"); err != nil {
		t.Fatalf("lake build (%s): %v %+v", release, err, res)
	}
	return root
}

type rpcClient struct {
	t   *testing.T
	w   io.Writer
	r   *bufio.Reader
	seq int
}

func (c *rpcClient) call(method string, params any) mcp.Response {
	c.t.Helper()
	c.seq++
	req := map[string]any{
		"jsonrpc": "2.0",
		"id":      c.seq,
		"method":  method,
	}
	if params != nil {
		req["params"] = params
	}
	b, err := json.Marshal(req)
	if err != nil {
		c.t.Fatalf("marshal request %s: %v", method, err)
	}
	if _, err := c.w.Write(append(b, '\n')); err != nil {
		c.t.Fatalf("write request %s: %v", method, err)
	}
	line, err := c.r.ReadBytes('\n')
	if err != nil {
		c.t.Fatalf("read response %s: %v", method, err)
	}
	var resp mcp.Response
	if err := json.Unmarshal(line, &resp); err != nil {
		c.t.Fatalf("unmarshal response %s (%q): %v", method, string(line), err)
	}
	return resp
}

func (c *rpcClient) notify(method string, params any) {
	c.t.Helper()
	req := map[string]any{
		"jsonrpc": "2.0",
		"method":  method,
	}
	if params != nil {
		req["params"] = params
	}
	b, err := json.Marshal(req)
	if err != nil {
		c.t.Fatalf("marshal notification %s: %v", method, err)
	}
	if _, err := c.w.Write(append(b, '\n')); err != nil {
		c.t.Fatalf("write notification %s: %v", method, err)
	}
}

func (c *rpcClient) callTool(name string, args map[string]any) (mcp.CallToolResult, map[string]any) {
	c.t.Helper()
	resp := c.call("tools/call", map[string]any{
		"name":      name,
		"arguments": args,
	})
	if resp.Error != nil {
		c.t.Fatalf("tools/call %s unexpected RPC error: %+v", name, resp.Error)
	}
	raw, err := json.Marshal(resp.Result)
	if err != nil {
		c.t.Fatalf("marshal tool result %s: %v", name, err)
	}
	var res mcp.CallToolResult
	if err := json.Unmarshal(raw, &res); err != nil {
		c.t.Fatalf("unmarshal CallToolResult %s: %v", name, err)
	}
	if len(res.Content) != 1 || res.Content[0].Type != "text" {
		c.t.Fatalf("tool %s expected 1 text content block, got %+v", name, res.Content)
	}
	var payload map[string]any
	if err := json.Unmarshal([]byte(res.Content[0].Text), &payload); err != nil {
		c.t.Fatalf("tool %s content text is not valid JSON (%q): %v", name, res.Content[0].Text, err)
	}
	if _, ok := payload["evidence_kind"]; !ok {
		c.t.Fatalf("tool %s payload missing evidence_kind: %+v", name, payload)
	}
	return res, payload
}

func TestNewServer_RequiresValidRoot(t *testing.T) {
	if _, err := mcp.NewServer(mcp.Config{}); err == nil {
		t.Fatal("expected error for empty Root")
	}
	if _, err := mcp.NewServer(mcp.Config{Root: "   "}); err == nil {
		t.Fatal("expected error for whitespace Root")
	}
	if _, err := mcp.NewServer(mcp.Config{Root: filepath.Join(t.TempDir(), "does-not-exist")}); err == nil {
		t.Fatal("expected error for nonexistent Root")
	}
	f := filepath.Join(t.TempDir(), "file.txt")
	if err := os.WriteFile(f, []byte("hi"), 0600); err != nil {
		t.Fatal(err)
	}
	if _, err := mcp.NewServer(mcp.Config{Root: f}); err == nil {
		t.Fatal("expected error when Root is a file, not directory")
	}
}

func TestProtocol_InitializeToolsListErrorsAndContainment(t *testing.T) {
	root := t.TempDir()
	outside := t.TempDir()
	outsideFile := filepath.Join(outside, "Secret.lean")
	if err := os.WriteFile(outsideFile, []byte("theorem secret : True := trivial\n"), 0600); err != nil {
		t.Fatal(err)
	}
	// Symlink inside root pointing outside root.
	symlinkDir := filepath.Join(root, "escape_dir")
	if err := os.Symlink(outside, symlinkDir); err != nil {
		t.Fatal(err)
	}
	symlinkFile := filepath.Join(root, "escape.lean")
	if err := os.Symlink(outsideFile, symlinkFile); err != nil {
		t.Fatal(err)
	}

	var stderr bytes.Buffer
	srv, err := mcp.NewServer(mcp.Config{
		Root:            root,
		MaxRequestBytes: 4096,
		Stderr:          &stderr,
	})
	if err != nil {
		t.Fatalf("NewServer: %v", err)
	}
	defer srv.Close()

	inR, inW := io.Pipe()
	outR, outW := io.Pipe()
	serveDone := make(chan error, 1)
	go func() {
		serveDone <- srv.Serve(t.Context(), inR, outW)
		_ = outW.Close()
	}()

	cli := &rpcClient{t: t, w: inW, r: bufio.NewReader(outR)}

	// 1. initialize
	initResp := cli.call("initialize", map[string]any{
		"protocolVersion": "2025-03-26",
		"clientInfo":      map[string]any{"name": "test-client", "version": "1.0"},
	})
	if initResp.Error != nil {
		t.Fatalf("initialize error: %+v", initResp.Error)
	}
	initBytes, _ := json.Marshal(initResp.Result)
	var initRes mcp.InitializeResult
	if err := json.Unmarshal(initBytes, &initRes); err != nil {
		t.Fatalf("decode initialize result: %v", err)
	}
	if initRes.ProtocolVersion != mcp.ProtocolVersion {
		t.Fatalf("protocolVersion = %q, want %q", initRes.ProtocolVersion, mcp.ProtocolVersion)
	}
	if initRes.ServerInfo.Name != "golean-mcp" || initRes.ServerInfo.Version != "0.1.0-exp" {
		t.Fatalf("unexpected serverInfo: %+v", initRes.ServerInfo)
	}
	if initRes.Capabilities.Tools == nil {
		t.Fatalf("expected tools capability in %+v", initRes.Capabilities)
	}

	// 2. notifications/initialized must produce NO response (next ping matches its own ID).
	cli.notify("notifications/initialized", map[string]any{})
	pingResp := cli.call("ping", nil)
	if pingResp.Error != nil {
		t.Fatalf("ping error: %+v", pingResp.Error)
	}

	// 3. tools/list — deterministic sorted 10 tools, zero shell/write tools.
	listResp := cli.call("tools/list", nil)
	if listResp.Error != nil {
		t.Fatalf("tools/list error: %+v", listResp.Error)
	}
	listBytes, _ := json.Marshal(listResp.Result)
	var listRes mcp.ToolsListResult
	if err := json.Unmarshal(listBytes, &listRes); err != nil {
		t.Fatalf("decode tools/list: %v", err)
	}
	wantTools := []string{
		"lean_candidates",
		"lean_challenge",
		"lean_check",
		"lean_export",
		"lean_fork",
		"lean_goals",
		"lean_release",
		"lean_search",
		"lean_try",
		"lean_verify",
	}
	gotTools := make([]string, len(listRes.Tools))
	for i, tool := range listRes.Tools {
		gotTools[i] = tool.Name
		if tool.Description == "" || tool.InputSchema == nil {
			t.Fatalf("tool %q missing description or inputSchema", tool.Name)
		}
		if !strings.Contains(strings.ToLower(tool.Description), "evidence kind") {
			t.Fatalf("tool %q description must mention evidence kind: %q", tool.Name, tool.Description)
		}
		lower := strings.ToLower(tool.Name)
		for _, forbidden := range []string{"exec", "shell", "write", "bash", "run_cmd"} {
			if strings.Contains(lower, forbidden) {
				t.Fatalf("forbidden tool name %q", tool.Name)
			}
		}
	}
	if !slices.Equal(gotTools, wantTools) {
		t.Fatalf("tools/list = %v, want %v", gotTools, wantTools)
	}

	// 4. Invalid JSON -> CodeParseError (-32700)
	if _, err := inW.Write([]byte("{not valid json\n")); err != nil {
		t.Fatal(err)
	}
	rawLine, err := cli.r.ReadBytes('\n')
	if err != nil {
		t.Fatal(err)
	}
	var parseResp mcp.Response
	if err := json.Unmarshal(rawLine, &parseResp); err != nil {
		t.Fatal(err)
	}
	if parseResp.Error == nil || parseResp.Error.Code != mcp.CodeParseError {
		t.Fatalf("expected parse error -32700, got %+v", parseResp)
	}

	// 5. Oversized request line -> CodeInvalidRequest (-32600), stream stays aligned!
	oversized := `{"jsonrpc":"2.0","id":99,"method":"ping","params":{"pad":"` + strings.Repeat("a", 5000) + `"}}` + "\n"
	if _, err := inW.Write([]byte(oversized)); err != nil {
		t.Fatal(err)
	}
	rawLine, err = cli.r.ReadBytes('\n')
	if err != nil {
		t.Fatal(err)
	}
	var bigResp mcp.Response
	if err := json.Unmarshal(rawLine, &bigResp); err != nil {
		t.Fatal(err)
	}
	if bigResp.Error == nil || bigResp.Error.Code != mcp.CodeInvalidRequest {
		t.Fatalf("expected oversized invalid request -32600, got %+v", bigResp)
	}

	// 6. Unknown method -> CodeMethodNotFound (-32601)
	unkMethod := cli.call("no/such/method", nil)
	if unkMethod.Error == nil || unkMethod.Error.Code != mcp.CodeMethodNotFound {
		t.Fatalf("expected method not found -32601, got %+v", unkMethod)
	}

	// 7. Unknown tool -> CodeInvalidParams (-32602)
	unkTool := cli.call("tools/call", map[string]any{"name": "shell_exec", "arguments": map[string]any{}})
	if unkTool.Error == nil || unkTool.Error.Code != mcp.CodeInvalidParams {
		t.Fatalf("expected unknown tool invalid params -32602, got %+v", unkTool)
	}

	// 8. Path containment rejections: .., absolute outside, symlink file, symlink dir (existing & virtual).
	escapePaths := []string{
		"../outside.lean",
		outsideFile,
		"escape.lean",
		"escape_dir/Secret.lean",
		"escape_dir/VirtualNew.lean",
	}
	for _, p := range escapePaths {
		res, payload := cli.callTool("lean_check", map[string]any{
			"file": p,
			"text": "theorem x : True := trivial\n",
		})
		if !res.IsError {
			t.Fatalf("expected lean_check path escape %q to fail, got %+v", p, payload)
		}
		if payload["evidence_kind"] != string(mcp.EvidenceEditor) {
			t.Fatalf("expected evidence_kind=editor, got %v", payload["evidence_kind"])
		}
		errMsg, _ := payload["error"].(string)
		if !strings.Contains(errMsg, "escapes trusted workspace root") {
			t.Fatalf("path %q expected escape error, got %q", p, errMsg)
		}
	}

	// Project escape on lean_search / lean_export / lean_goals / lean_verify.
	for _, tc := range []struct {
		tool string
		args map[string]any
		kind mcp.EvidenceKind
	}{
		{"lean_search", map[string]any{"project": "../"}, mcp.EvidenceIndex},
		{"lean_search", map[string]any{"project": "escape_dir"}, mcp.EvidenceIndex},
		{"lean_export", map[string]any{"project": outside}, mcp.EvidenceIndex},
		{"lean_goals", map[string]any{"project": "../", "statement": "True"}, mcp.EvidenceTacticProvisional},
		{"lean_verify", map[string]any{"project": "escape_dir", "statement": "True", "script": []string{"trivial"}}, mcp.EvidenceKernelVerified},
	} {
		res, payload := cli.callTool(tc.tool, tc.args)
		if !res.IsError {
			t.Fatalf("expected %s escape to fail: %+v", tc.tool, payload)
		}
		if payload["evidence_kind"] != string(tc.kind) {
			t.Fatalf("%s evidence_kind = %v, want %s", tc.tool, payload["evidence_kind"], tc.kind)
		}
		errMsg, _ := payload["error"].(string)
		if !strings.Contains(errMsg, "escapes trusted workspace root") {
			t.Fatalf("%s expected escape error, got %q", tc.tool, errMsg)
		}
	}

	_ = inW.Close()
	if err := <-serveDone; err != nil {
		t.Fatalf("Serve returned error on clean EOF: %v", err)
	}
}

func TestChallengeAndMaxOutputBytesAndTimeout(t *testing.T) {
	root := t.TempDir()

	// Normal output budget: verify all 5 challenge kinds.
	srv, err := mcp.NewServer(mcp.Config{Root: root})
	if err != nil {
		t.Fatal(err)
	}
	defer srv.Close()

	call := func(name string, args map[string]any) (mcp.CallToolResult, map[string]any) {
		t.Helper()
		raw, _ := json.Marshal(map[string]any{
			"jsonrpc": "2.0",
			"id":      1,
			"method":  "tools/call",
			"params": map[string]any{
				"name":      name,
				"arguments": args,
			},
		})
		resp, send := srv.HandleMessage(t.Context(), raw)
		if !send || resp.Error != nil {
			t.Fatalf("HandleMessage(%s) error: %+v", name, resp.Error)
		}
		res := resp.Result.(mcp.CallToolResult)
		var payload map[string]any
		if err := json.Unmarshal([]byte(res.Content[0].Text), &payload); err != nil {
			t.Fatalf("unmarshal payload: %v", err)
		}
		return res, payload
	}

	for _, tc := range []struct {
		name       string
		args       map[string]any
		wantStatus string
	}{
		{"left_cancel_refuted", map[string]any{"kind": "left_cancel", "max_size": 3, "require_surjective_g": false}, "refuted"},
		{"left_cancel_passed", map[string]any{"kind": "left_cancel", "max_size": 3, "require_surjective_g": true}, "passed"},
		{"guarded_bitvec_vacuous", map[string]any{"kind": "guarded_bitvec", "preset": "vacuous_guard"}, "refuted"},
		{"guarded_bitvec_clean", map[string]any{"kind": "guarded_bitvec", "preset": "midpoint"}, "passed"},
		{"predictive_fork", map[string]any{"kind": "predictive", "system": "fork"}, "refuted"},
		{"predictive_hidden", map[string]any{"kind": "predictive", "system": "hidden"}, "passed"},
		{"equality_clean", map[string]any{"kind": "equality"}, "passed"},
		{"equality_mutated", map[string]any{"kind": "equality", "mutate_decode0": true}, "refuted"},
	} {
		t.Run(tc.name, func(t *testing.T) {
			res, payload := call("lean_challenge", tc.args)
			if res.IsError {
				t.Fatalf("unexpected tool error: %+v", payload)
			}
			if payload["evidence_kind"] != string(mcp.EvidenceChallenge) {
				t.Fatalf("evidence_kind = %v, want challenge", payload["evidence_kind"])
			}
			if payload["kernel_verified"] != false {
				t.Fatalf("expected kernel_verified=false, got %v", payload["kernel_verified"])
			}
			if payload["status"] != tc.wantStatus {
				t.Fatalf("status = %v, want %s", payload["status"], tc.wantStatus)
			}
		})
	}

	res, payload := call("lean_challenge", map[string]any{"kind": "paired_controls"})
	if res.IsError || payload["all_passed"] != true {
		t.Fatalf("paired_controls failed: %+v", payload)
	}

	// MaxOutputBytes enforcement: small limit must reject/truncate cleanly with metadata.
	smallSrv, err := mcp.NewServer(mcp.Config{
		Root:           root,
		MaxOutputBytes: 256,
	})
	if err != nil {
		t.Fatal(err)
	}
	defer smallSrv.Close()

	raw, _ := json.Marshal(map[string]any{
		"jsonrpc": "2.0",
		"id":      1,
		"method":  "tools/call",
		"params": map[string]any{
			"name":      "lean_challenge",
			"arguments": map[string]any{"kind": "paired_controls"},
		},
	})
	resp, _ := smallSrv.HandleMessage(t.Context(), raw)
	smallRes := resp.Result.(mcp.CallToolResult)
	if !smallRes.IsError {
		t.Fatalf("expected oversized output to set isError=true")
	}
	if len(smallRes.Content[0].Text) > 256 {
		t.Fatalf("bounded text length %d exceeds MaxOutputBytes=256: %s", len(smallRes.Content[0].Text), smallRes.Content[0].Text)
	}
	var smallPayload map[string]any
	if err := json.Unmarshal([]byte(smallRes.Content[0].Text), &smallPayload); err != nil {
		t.Fatal(err)
	}
	if smallPayload["truncated"] != true || smallPayload["evidence_kind"] != string(mcp.EvidenceChallenge) {
		t.Fatalf("expected truncated=true and evidence_kind=challenge, got %+v", smallPayload)
	}

	// Deadline enforcement: expired context returns inconclusive/timeout cleanly.
	expiredCtx, cancel := context.WithDeadline(t.Context(), time.Now().Add(-time.Second))
	defer cancel()
	lcRaw, _ := json.Marshal(map[string]any{
		"jsonrpc": "2.0",
		"id":      2,
		"method":  "tools/call",
		"params": map[string]any{
			"name":      "lean_challenge",
			"arguments": map[string]any{"kind": "left_cancel", "max_size": 3},
		},
	})
	expResp, _ := srv.HandleMessage(expiredCtx, lcRaw)
	expRes := expResp.Result.(mcp.CallToolResult)
	var expPayload map[string]any
	if err := json.Unmarshal([]byte(expRes.Content[0].Text), &expPayload); err != nil {
		t.Fatal(err)
	}
	if expPayload["status"] != "inconclusive" {
		t.Fatalf("expected expired deadline left_cancel to return inconclusive, got %+v", expPayload)
	}
}

func TestLiveStdioRoundTrip_All10Tools(t *testing.T) {
	root := buildLeanFixture(t, "v4.37.1")
	demoPath := filepath.Join(root, "Demo.lean")
	origDemo, err := os.ReadFile(demoPath)
	if err != nil {
		t.Fatal(err)
	}

	var stderr bytes.Buffer
	srv, err := mcp.NewServer(mcp.Config{
		Root:           root,
		MaxSessions:    4,
		MaxStates:      64,
		DefaultTimeout: 2 * time.Minute,
		UseCache:       true,
		Stderr:         &stderr,
	})
	if err != nil {
		t.Fatalf("NewServer: %v", err)
	}
	defer srv.Close()

	inR, inW := io.Pipe()
	outR, outW := io.Pipe()
	serveDone := make(chan error, 1)
	go func() {
		serveDone <- srv.Serve(t.Context(), inR, outW)
		_ = outW.Close()
	}()

	cli := &rpcClient{t: t, w: inW, r: bufio.NewReader(outR)}

	// initialize + notifications/initialized + tools/list
	initResp := cli.call("initialize", map[string]any{"protocolVersion": "2025-03-26"})
	if initResp.Error != nil {
		t.Fatalf("initialize: %+v", initResp.Error)
	}
	cli.notify("notifications/initialized", nil)
	listResp := cli.call("tools/list", nil)
	if listResp.Error != nil {
		t.Fatalf("tools/list: %+v", listResp.Error)
	}

	// 1. lean_check: advisory editor diagnostics with error + valid buffer; verify disk untouched!
	checkErrRes, checkErrPayload := cli.callTool("lean_check", map[string]any{
		"file": "Demo.lean",
		"text": "import Base\ntheorem broken : Nat := \"not_a_nat\"\n",
	})
	if checkErrRes.IsError {
		t.Fatalf("lean_check failed: %+v", checkErrPayload)
	}
	if checkErrPayload["evidence_kind"] != string(mcp.EvidenceEditor) ||
		checkErrPayload["advisory"] != true ||
		checkErrPayload["kernel_verified"] != false {
		t.Fatalf("lean_check epistemic tags wrong: %+v", checkErrPayload)
	}
	if errCount, _ := checkErrPayload["error_count"].(float64); errCount < 1 {
		t.Fatalf("expected >= 1 diagnostic error in broken buffer, got %+v", checkErrPayload)
	}
	// Verify disk file was NOT modified.
	afterDemo, err := os.ReadFile(demoPath)
	if err != nil || !bytes.Equal(origDemo, afterDemo) {
		t.Fatalf("lean_check must not write to disk")
	}

	// 2. lean_goals: open goal and inspect it.
	const stmt = "∀ (a b : Nat), a + b = b + a ∧ a + 0 = a"
	goalRes, goalPayload := cli.callTool("lean_goals", map[string]any{
		"modules":   []string{"Demo"},
		"statement": stmt,
	})
	if goalRes.IsError {
		t.Fatalf("lean_goals failed: %+v", goalPayload)
	}
	if goalPayload["evidence_kind"] != string(mcp.EvidenceTacticProvisional) || goalPayload["kernel_verified"] != false {
		t.Fatalf("lean_goals epistemic tags wrong: %+v", goalPayload)
	}
	rootStateID, _ := goalPayload["state_id"].(string)
	if rootStateID == "" {
		t.Fatalf("missing state_id: %+v", goalPayload)
	}

	inspectRes, inspectPayload := cli.callTool("lean_goals", map[string]any{"state_id": rootStateID})
	if inspectRes.IsError || inspectPayload["state_id"] != rootStateID {
		t.Fatalf("lean_goals inspect failed: %+v", inspectPayload)
	}

	// 3. lean_fork: fork rootStateID.
	forkRes, forkPayload := cli.callTool("lean_fork", map[string]any{"state_id": rootStateID})
	if forkRes.IsError {
		t.Fatalf("lean_fork failed: %+v", forkPayload)
	}
	if forkPayload["evidence_kind"] != string(mcp.EvidenceTacticProvisional) {
		t.Fatalf("lean_fork evidence_kind wrong: %+v", forkPayload)
	}
	forkID, _ := forkPayload["state_id"].(string)
	if forkID == "" || forkID == rootStateID {
		t.Fatalf("expected distinct fork state_id, got %q", forkID)
	}

	// 4. lean_try: TryMany with no-progress, progress, closing, failing, and sorry tactics.
	tryRes, tryPayload := cli.callTool("lean_try", map[string]any{
		"state_id": forkID,
		"tactics": []string{
			"skip",
			"intro a b",
			"intro a b; omega",
			"exact Nat.zero",
			"sorry",
		},
	})
	if tryRes.IsError {
		t.Fatalf("lean_try failed: %+v", tryPayload)
	}
	if tryPayload["evidence_kind"] != string(mcp.EvidenceTacticProvisional) || tryPayload["kernel_verified"] != false {
		t.Fatalf("lean_try epistemic tags wrong: %+v", tryPayload)
	}
	steps, _ := tryPayload["steps"].([]any)
	if len(steps) != 5 {
		t.Fatalf("expected 5 step results, got %d", len(steps))
	}
	stepAt := func(i int) map[string]any { return steps[i].(map[string]any) }
	if stepAt(0)["outcome"] != "no_progress" {
		t.Fatalf("step 0 (skip) = %+v", stepAt(0))
	}
	if stepAt(1)["outcome"] != "progress" {
		t.Fatalf("step 1 (intro a b) = %+v", stepAt(1))
	}
	if stepAt(2)["outcome"] != "closed" || stepAt(2)["closed"] != true {
		t.Fatalf("step 2 (omega) = %+v", stepAt(2))
	}
	if stepAt(3)["outcome"] != "failed" {
		t.Fatalf("step 3 (exact Nat.zero) = %+v", stepAt(3))
	}
	if stepAt(4)["outcome"] != "sorry_rejected" || stepAt(4)["has_sorry"] != true {
		t.Fatalf("step 4 (sorry) = %+v", stepAt(4))
	}
	closedStateID, _ := stepAt(2)["state_id"].(string)
	sorryStateID, _ := stepAt(4)["state_id"].(string)

	// 5. lean_search: cold capture + warm cache hit.
	searchRes1, searchPayload1 := cli.callTool("lean_search", map[string]any{
		"modules":     []string{"Base", "Demo"},
		"goal_target": "∀ (a b : Nat), a + b = b + a",
		"limit":       5,
	})
	if searchRes1.IsError {
		t.Fatalf("lean_search failed: %+v", searchPayload1)
	}
	if searchPayload1["evidence_kind"] != string(mcp.EvidenceIndex) || searchPayload1["cached"] != false {
		t.Fatalf("lean_search cold mismatch: %+v", searchPayload1)
	}
	hits1, _ := searchPayload1["hits"].([]any)
	if len(hits1) == 0 {
		t.Fatalf("expected non-empty search hits: %+v", searchPayload1)
	}
	searchRes2, searchPayload2 := cli.callTool("lean_search", map[string]any{
		"modules":     []string{"Base", "Demo"},
		"goal_target": "∀ (a b : Nat), a + b = b + a",
		"limit":       5,
	})
	if searchRes2.IsError || searchPayload2["cached"] != true {
		t.Fatalf("expected second lean_search call to hit cache: %+v", searchPayload2)
	}

	// 6. lean_export: bounded filtered export including full Expr for lean_candidates Mode B.
	expRes, expPayload := cli.callTool("lean_export", map[string]any{
		"modules":      []string{"Base"},
		"name":         "baseComm",
		"include_expr": true,
		"limit":        5,
	})
	if expRes.IsError {
		t.Fatalf("lean_export failed: %+v", expPayload)
	}
	if expPayload["evidence_kind"] != string(mcp.EvidenceIndex) {
		t.Fatalf("lean_export evidence_kind wrong: %+v", expPayload)
	}
	records, _ := expPayload["records"].([]any)
	if len(records) != 1 {
		t.Fatalf("expected 1 exported record for baseComm, got %+v", expPayload)
	}
	recMap := records[0].(map[string]any)
	recJSON, _ := json.Marshal(recMap)
	var exported struct {
		Universes []string       `json:"universes"`
		Statement synthesis.Expr `json:"statement"`
		Body      synthesis.Expr `json:"body"`
	}
	if err := json.Unmarshal(recJSON, &exported); err != nil {
		t.Fatalf("decode exported record: %v", err)
	}

	// 7a. lean_candidates Mode A: rank & verify on disposable forks for ∀ (a b : Nat), a + b = b + a.
	candGoalRes, candGoalPayload := cli.callTool("lean_goals", map[string]any{
		"modules":   []string{"Demo"},
		"statement": "∀ (a b : Nat), a + b = b + a",
	})
	if candGoalRes.IsError {
		t.Fatalf("lean_goals for candidates failed: %+v", candGoalPayload)
	}
	candGoalID := candGoalPayload["state_id"].(string)

	candRes, candPayload := cli.callTool("lean_candidates", map[string]any{
		"state_id":       candGoalID,
		"modules":        []string{"Base", "Demo"},
		"max_candidates": 5,
	})
	if candRes.IsError {
		t.Fatalf("lean_candidates Mode A failed: %+v", candPayload)
	}
	if candPayload["verified"] != true || candPayload["kernel_verified"] != true ||
		candPayload["evidence_kind"] != string(mcp.EvidenceKernelVerified) {
		t.Fatalf("lean_candidates Mode A expected verified kernel evidence, got %+v", candPayload)
	}

	// 7b. lean_candidates Mode B: direct synthesis.Checker kernel check on exported candidate.
	candBRes, candBPayload := cli.callTool("lean_candidates", map[string]any{
		"modules": []string{"Base"},
		"candidates": []synthesis.Candidate{{
			Parameters: len(exported.Universes),
			Statement:  exported.Statement,
			Proof:      exported.Body,
		}},
	})
	if candBRes.IsError {
		t.Fatalf("lean_candidates Mode B failed: %+v", candBPayload)
	}
	if candBPayload["evidence_kind"] != string(mcp.EvidenceKernelVerified) || candBPayload["kernel_verified"] != true {
		t.Fatalf("lean_candidates Mode B expected kernel_verified=true, got %+v", candBPayload)
	}

	// 8. lean_challenge: bounded refutation.
	chalRes, chalPayload := cli.callTool("lean_challenge", map[string]any{
		"kind":                 "left_cancel",
		"max_size":             3,
		"require_surjective_g": false,
	})
	if chalRes.IsError || chalPayload["evidence_kind"] != string(mcp.EvidenceChallenge) || chalPayload["status"] != "refuted" {
		t.Fatalf("lean_challenge unexpected result: %+v", chalPayload)
	}

	// 9a. lean_verify Mode A: independent kernel verification of closed state.
	verRes, verPayload := cli.callTool("lean_verify", map[string]any{
		"state_id": closedStateID,
	})
	if verRes.IsError {
		t.Fatalf("lean_verify failed: %+v", verPayload)
	}
	if verPayload["evidence_kind"] != string(mcp.EvidenceKernelVerified) ||
		verPayload["kernel_verified"] != true ||
		verPayload["verified"] != true {
		t.Fatalf("lean_verify expected verified=true kernel_verified=true, got %+v", verPayload)
	}

	// 9b. lean_verify negative control: sorry state MUST NOT verify!
	sorryVerRes, sorryVerPayload := cli.callTool("lean_verify", map[string]any{
		"state_id": sorryStateID,
	})
	if sorryVerRes.IsError {
		t.Fatalf("lean_verify on sorry should return structured rejection, got error: %+v", sorryVerPayload)
	}
	if sorryVerPayload["evidence_kind"] != string(mcp.EvidenceKernelVerified) ||
		sorryVerPayload["verified"] != false ||
		sorryVerPayload["kernel_verified"] != false ||
		sorryVerPayload["has_sorry"] != true {
		t.Fatalf("lean_verify must reject sorry proof: %+v", sorryVerPayload)
	}

	// 9c. lean_verify Mode B: standalone script replay via prooftrace.Replay.
	scriptVerRes, scriptVerPayload := cli.callTool("lean_verify", map[string]any{
		"modules":   []string{"Demo"},
		"statement": stmt,
		"script":    []string{"intro a b", "omega"},
	})
	if scriptVerRes.IsError || scriptVerPayload["verified"] != true || scriptVerPayload["kernel_verified"] != true {
		t.Fatalf("lean_verify script replay failed: %+v", scriptVerPayload)
	}

	// 10. lean_release + verify stale handles are rejected!
	relRes, relPayload := cli.callTool("lean_release", map[string]any{
		"state_ids": []string{rootStateID, forkID, closedStateID, sorryStateID, candGoalID},
	})
	if relRes.IsError {
		t.Fatalf("lean_release failed: %+v", relPayload)
	}
	staleGoalsRes, staleGoalsPayload := cli.callTool("lean_goals", map[string]any{"state_id": rootStateID})
	if !staleGoalsRes.IsError {
		t.Fatalf("expected released handle %q to be rejected by lean_goals, got %+v", rootStateID, staleGoalsPayload)
	}
	staleTryRes, staleTryPayload := cli.callTool("lean_try", map[string]any{"state_id": forkID, "tactic": "skip"})
	if !staleTryRes.IsError {
		t.Fatalf("expected released handle %q to be rejected by lean_try, got %+v", forkID, staleTryPayload)
	}

	_ = inW.Close()
	if err := <-serveDone; err != nil {
		t.Fatalf("Serve error: %v", err)
	}
}

func TestLiveResourceCaps_MaxStatesAndMaxSessions(t *testing.T) {
	root := buildLeanFixture(t, "v4.37.1")

	srv, err := mcp.NewServer(mcp.Config{
		Root:           root,
		MaxSessions:    1,
		MaxStates:      2,
		DefaultTimeout: 2 * time.Minute,
		UseCache:       true,
	})
	if err != nil {
		t.Fatal(err)
	}
	defer srv.Close()

	callTool := func(name string, args map[string]any) (mcp.CallToolResult, map[string]any) {
		t.Helper()
		raw, _ := json.Marshal(map[string]any{
			"jsonrpc": "2.0",
			"id":      1,
			"method":  "tools/call",
			"params":  map[string]any{"name": name, "arguments": args},
		})
		resp, _ := srv.HandleMessage(t.Context(), raw)
		if resp.Error != nil {
			t.Fatalf("RPC error for %s: %+v", name, resp.Error)
		}
		res := resp.Result.(mcp.CallToolResult)
		var payload map[string]any
		if err := json.Unmarshal([]byte(res.Content[0].Text), &payload); err != nil {
			t.Fatal(err)
		}
		return res, payload
	}

	// Open 1 proofstate session + 1 state (1/1 sessions, 1/2 states).
	r1, p1 := callTool("lean_goals", map[string]any{"modules": []string{"Demo"}, "statement": "True"})
	if r1.IsError {
		t.Fatalf("first goal failed: %+v", p1)
	}
	s1 := p1["state_id"].(string)
	sessID := p1["session_id"].(string)

	// Opening an editor session while MaxSessions=1 is full must fail cleanly.
	edFail, edPayload := callTool("lean_check", map[string]any{"file": "Demo.lean", "text": "import Base\n"})
	if !edFail.IsError || !strings.Contains(edPayload["error"].(string), "session limit reached") {
		t.Fatalf("expected MaxSessions=1 enforcement, got %+v", edPayload)
	}

	// Fork to reach 2/2 states.
	r2, p2 := callTool("lean_fork", map[string]any{"state_id": s1})
	if r2.IsError {
		t.Fatalf("second state (fork) failed: %+v", p2)
	}
	s2 := p2["state_id"].(string)

	// 3rd state must fail with max_states error.
	r3, p3 := callTool("lean_fork", map[string]any{"state_id": s1})
	if !r3.IsError || !strings.Contains(p3["error"].(string), "live state limit reached") {
		t.Fatalf("expected MaxStates=2 enforcement, got %+v", p3)
	}

	// Release s2 -> now we can fork again!
	rel, relPayload := callTool("lean_release", map[string]any{"state_id": s2})
	if rel.IsError {
		t.Fatalf("release s2 failed: %+v", relPayload)
	}
	r4, p4 := callTool("lean_fork", map[string]any{"state_id": s1})
	if r4.IsError {
		t.Fatalf("fork after release should succeed: %+v", p4)
	}

	// Close the proofstate session -> now opening an editor session succeeds!
	closeRes, closePayload := callTool("lean_release", map[string]any{"session_id": sessID})
	if closeRes.IsError {
		t.Fatalf("close session failed: %+v", closePayload)
	}
	edOK, edOKPayload := callTool("lean_check", map[string]any{"file": "Demo.lean", "text": "import Base\n"})
	if edOK.IsError || edOKPayload["evidence_kind"] != string(mcp.EvidenceEditor) {
		t.Fatalf("editor check after closing proofstate session failed: %+v", edOKPayload)
	}
}
