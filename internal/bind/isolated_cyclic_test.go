package bind

import (
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/liblean"
	"github.com/tmc/golean/toolchain"
)

func TestIsolatedCyclicInductive(t *testing.T) {
	const desc = `{
		"root": "Cyc",
		"modules": ["Cyc"],
		"types": [{
			"name": "Cyc.Chain",
			"ir": "object",
			"structure": false,
			"params": 0,
			"indices": 0,
			"recursive": true,
			"trivial": null,
			"ctors": [
				{"name": "Cyc.Chain.nil", "ctor": {"name": "Cyc.Chain.nil", "cidx": 0, "size": 0, "usize": 0, "ssize": 0}, "arity": 0, "fields": []},
				{"name": "Cyc.Chain.cons", "ctor": {"name": "Cyc.Chain.cons", "cidx": 1, "size": 1, "usize": 0, "ssize": 8}, "arity": 2, "fields": [
					{"name": "head", "type": {"kind": "const", "name": "UInt64"}, "layout": ["scalar", 8, 0, "u64"]},
					{"name": "tail", "type": {"kind": "const", "name": "Cyc.Chain"}, "layout": ["object", 0]}
				]}
			]
		}],
		"policy": [],
		"axioms": [],
		"missing": [],
		"theorems": [],
		"decls": [{"name": "Cyc.chainEcho", "params": [{"ty": "object"}], "type": "object"}],
		"exports": [{"decl": "Cyc.chainEcho", "module": "Cyc", "export": "cyc_chain_echo", "params": [{"name": "c", "type": {"kind": "const", "name": "Cyc.Chain"}}], "ret": {"kind": "const", "name": "Cyc.Chain"}}]
	}`

	rec := &compiler.Record{
		Schema:  1,
		Root:    "Cyc",
		Profile: toolchain.Profile{Release: liblean.HeaderRelease, Revision: liblean.HeaderCommit},
		Raw:     json.RawMessage(desc),
	}
	genSrc, err := Generate("main", rec)
	if err != nil {
		t.Fatalf("Generate: %v", err)
	}

	root, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	list := exec.CommandContext(t.Context(), "go", "list", "-m", "-f", "{{.Version}}", "github.com/ebitengine/purego")
	list.Dir = root
	list.Env = append(os.Environ(), "GOWORK=off")
	pvOut, err := list.CombinedOutput()
	if err != nil {
		t.Fatalf("go list purego: %v\n%s", err, pvOut)
	}
	puregoVersion := strings.TrimSpace(string(pvOut))

	dir := t.TempDir()
	goMod := fmt.Sprintf("module cyctest\n\ngo 1.25.0\n\nrequire (\n\tgithub.com/tmc/golean v0.0.0\n\tgithub.com/ebitengine/purego %s\n)\n\nreplace github.com/tmc/golean => %s\n", puregoVersion, root)
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(goMod), 0600); err != nil {
		t.Fatal(err)
	}
	goSum, err := os.ReadFile(filepath.Join(root, "go.sum"))
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "go.sum"), goSum, 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "cyc_gen.go"), genSrc, 0600); err != nil {
		t.Fatal(err)
	}
	const mainSrc = `package main

import (
	"context"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"os/exec"
	"time"
)

func main() {
	if os.Getenv("CYCTEST_FAKE_WORKER") == "1" {
		b, _ := json.Marshal(isolatedHello{
			GoleanIsolated: true,
			Nonce:          os.Getenv("GOLEAN_ISOLATED_NONCE"),
			Digest:         GeneratedABIDigest,
		})
		_, _ = os.Stdout.Write(append(b, '\n'))
		_, _ = io.Copy(io.Discard, os.Stdin)
		return
	}
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Second)
	defer cancel()
	ib, err := OpenIsolated(ctx, "unused", WithWorkerCommand(func(wctx context.Context) *exec.Cmd {
		cmd := exec.CommandContext(wctx, os.Args[0])
		cmd.Env = append(os.Environ(), "CYCTEST_FAKE_WORKER=1")
		return cmd
	}))
	if err != nil {
		fmt.Fprintf(os.Stderr, "OpenIsolated: %v\n", err)
		os.Exit(1)
	}
	defer ib.Close()

	cyc := &ChainCons{Head: 1}
	cyc.Tail = cyc
	if _, err := ib.ChainEcho(ctx, cyc); err == nil {
		fmt.Fprintln(os.Stderr, "expected error for cyclic Chain, got nil")
		os.Exit(2)
	}
}
`
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(mainSrc), 0600); err != nil {
		t.Fatal(err)
	}

	cmd := exec.CommandContext(t.Context(), "go", "run", "-mod=readonly", ".")
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "GOWORK=off", "CGO_ENABLED=0")
	out, err := cmd.CombinedOutput()
	if err != nil {
		if strings.Contains(string(out), "stack overflow") {
			t.Fatalf("IsolatedBindings.ChainEcho overflowed stack on cyclic inductive:\n%s", out)
		}
		t.Fatalf("IsolatedBindings.ChainEcho failed (%v):\n%s", err, out)
	}
}
