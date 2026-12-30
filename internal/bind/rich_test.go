package bind_test

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"go/parser"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/internal/bind"
	"github.com/tmc/golean/liblean"
	"github.com/tmc/golean/toolchain"
)

func TestRichFixtureSourceOnly(t *testing.T) {
	dir := filepath.Join("testdata", "rich")
	for _, name := range []string{"lean-toolchain", "lakefile.toml", "Rich.lean", "Unsupported.lean"} {
		if _, err := os.Stat(filepath.Join(dir, name)); err != nil {
			t.Fatalf("missing fixture file %s: %v", name, err)
		}
	}
	if _, err := os.Stat(filepath.Join(dir, ".lake")); !os.IsNotExist(err) {
		t.Fatalf("fixture directory must not contain .lake build outputs")
	}
	tc, err := os.ReadFile(filepath.Join(dir, "lean-toolchain"))
	if err != nil {
		t.Fatal(err)
	}
	want := "leanprover/lean4:" + liblean.HeaderRelease
	if got := strings.TrimSpace(string(tc)); got != want {
		t.Fatalf("lean-toolchain = %q, want %q", got, want)
	}
}

func TestRichGenerateParsesCleanly(t *testing.T) {
	const desc = `{
		"root": "Rich",
		"modules": ["Rich"],
		"types": [
			{
				"name": "Rich.Packet",
				"ir": "object",
				"structure": true,
				"params": 0,
				"indices": 0,
				"recursive": false,
				"trivial": null,
				"ctors": [{
					"name": "Rich.Packet.mk",
					"ctor": {"name": "Rich.Packet.mk", "cidx": 0, "size": 0, "usize": 0, "ssize": 16},
					"arity": 5,
					"fields": [
						{"name": "tag", "type": {"kind": "const", "name": "UInt8"}, "layout": ["scalar", 1, 14, "u8"]},
						{"name": "ok", "type": {"kind": "const", "name": "Bool"}, "layout": ["scalar", 1, 15, "u8"]},
						{"name": "seq", "type": {"kind": "const", "name": "UInt16"}, "layout": ["scalar", 2, 12, "u16"]},
						{"name": "id", "type": {"kind": "const", "name": "UInt32"}, "layout": ["scalar", 4, 8, "u32"]},
						{"name": "payload", "type": {"kind": "const", "name": "UInt64"}, "layout": ["scalar", 8, 0, "u64"]}
					]
				}]
			}
		],
		"policy": [],
		"axioms": [],
		"missing": [],
		"theorems": [],
		"decls": [
			{"name": "Rich.baEcho", "params": [{"ty": "object"}], "type": "object"},
			{"name": "Rich.optEcho", "params": [{"ty": "tobject"}], "type": "tobject"},
			{"name": "Rich.packetEcho", "params": [{"ty": "object"}], "type": "object"}
		],
		"exports": [
			{"decl": "Rich.baEcho", "module": "Rich", "export": "rich_ba_echo", "params": [{"name": "b", "type": {"kind": "const", "name": "ByteArray"}}], "ret": {"kind": "const", "name": "ByteArray"}},
			{"decl": "Rich.optEcho", "module": "Rich", "export": "rich_opt_echo", "params": [{"name": "x", "type": {"kind": "const", "name": "Option", "args": [{"kind": "const", "name": "UInt64"}]}}], "ret": {"kind": "const", "name": "Option", "args": [{"kind": "const", "name": "UInt64"}]}},
			{"decl": "Rich.packetEcho", "module": "Rich", "export": "rich_packet_echo", "params": [{"name": "p", "type": {"kind": "const", "name": "Rich.Packet"}}], "ret": {"kind": "const", "name": "Rich.Packet"}}
		]
	}`
	rec := &compiler.Record{
		Schema:  1,
		Root:    "Rich",
		Profile: toolchain.Profile{Release: liblean.HeaderRelease, Revision: liblean.HeaderCommit},
		Raw:     json.RawMessage(desc),
	}
	src, err := bind.Generate("richbind", rec)
	if err != nil {
		t.Fatalf("Generate: %v", err)
	}
	fset := token.NewFileSet()
	if _, err := parser.ParseFile(fset, "rich_gen.go", src, parser.AllErrors); err != nil {
		t.Fatalf("generated source does not parse: %v\n%s", err, src)
	}
	text := string(src)
	for _, want := range []string{
		"BaEcho func(a0 []byte) ([]byte, error)",
		"OptEcho func(a0 *uint64) (*uint64, error)",
		"PacketEcho func(a0 Packet) (Packet, error)",
		"type Packet struct {",
	} {
		if !strings.Contains(text, want) {
			t.Errorf("generated code missing %q", want)
		}
	}
}

func requireNativeRich(t *testing.T) {
	t.Helper()
	if os.Getenv("GOLEAN_TEST_RICH") == "" && os.Getenv("GOLEAN_TEST_HELLO") == "" {
		t.Skip("set GOLEAN_TEST_RICH=1 (or GOLEAN_TEST_HELLO=1) to run native Lean 4.37.1 tests")
	}
}

func repoRoot(t *testing.T) string {
	t.Helper()
	root, err := filepath.Abs(filepath.Join("..", ".."))
	if err != nil {
		t.Fatal(err)
	}
	if _, err := os.Stat(filepath.Join(root, "go.mod")); err != nil {
		t.Fatalf("repo root %s missing go.mod: %v", root, err)
	}
	return root
}

func copyDirFiles(t *testing.T, srcDir, dstDir string, names []string) {
	t.Helper()
	for _, name := range names {
		data, err := os.ReadFile(filepath.Join(srcDir, name))
		if err != nil {
			t.Fatalf("read %s: %v", name, err)
		}
		if err := os.WriteFile(filepath.Join(dstDir, name), data, 0600); err != nil {
			t.Fatalf("write %s: %v", name, err)
		}
	}
}

func runCmd(t *testing.T, cmd *exec.Cmd) []byte {
	t.Helper()
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("%s failed: %v\n%s", strings.Join(cmd.Args, " "), err, out)
	}
	return out
}

func TestRichNative(t *testing.T) {
	requireNativeRich(t)

	ctx := t.Context()
	root := repoRoot(t)
	dir := t.TempDir()
	copyDirFiles(t, filepath.Join("testdata", "rich"), dir, []string{
		"lean-toolchain",
		"lakefile.toml",
		"Rich.lean",
		"Oracle.lean",
		"Unsupported.lean",
	})

	tc, err := toolchain.Project(ctx, dir)
	if err != nil {
		t.Fatalf("toolchain.Project: %v", err)
	}

	buildCmd := tc.Command(ctx, "lake", "build", "Rich")
	buildCmd.Dir = dir
	runCmd(t, buildCmd)

	rec, err := compiler.Inspect(ctx, tc, dir, "Rich")
	if err != nil {
		t.Fatalf("compiler.Inspect(Rich): %v", err)
	}
	genSrc, err := bind.Generate("richbind", rec)
	if err != nil {
		t.Fatalf("bind.Generate(Rich): %v", err)
	}

	// Verify the CLI `golean bind` produces byte-identical output to bind.Generate.
	cliCmd := exec.CommandContext(ctx, "go", "run", "./cmd/golean", "bind", dir, "Rich", "richbind")
	cliCmd.Dir = root
	cliCmd.Env = append(os.Environ(), "GOWORK=off")
	cliOut, err := cliCmd.Output()
	if err != nil {
		var ee *exec.ExitError
		if errors.As(err, &ee) {
			t.Fatalf("golean bind failed: %v\n%s", err, ee.Stderr)
		}
		t.Fatalf("golean bind failed: %v", err)
	}
	if !bytes.Equal(cliOut, genSrc) {
		t.Fatalf("golean bind output differs from bind.Generate (cli=%d bytes, lib=%d bytes)", len(cliOut), len(genSrc))
	}

	// Compile Rich.lean directly with `lean -c` (matching examples/hello/main.go
	// so the module initializer symbol is initialize_Rich) into a shared library.
	libExt := ".so"
	if runtime.GOOS == "darwin" {
		libExt = ".dylib"
	}
	libPath := filepath.Join(dir, "librich"+libExt)
	cFile := filepath.Join(dir, "Rich.c")
	leanCmd := tc.Command(ctx, "lean", "-c", cFile, "Rich.lean")
	leanCmd.Dir = dir
	runCmd(t, leanCmd)
	libdir := filepath.Dir(tc.RuntimePath())
	ccCmd := tc.Command(ctx, "leanc",
		"-DLEAN_EXPORTING", "-fPIC", "-shared",
		"-o", libPath, cFile,
		"-L"+libdir, "-lleanshared", "-Wl,-rpath,"+libdir,
	)
	ccCmd.Dir = dir
	runCmd(t, ccCmd)

	// Assemble an isolated CGO_ENABLED=0 Go test harness in t.TempDir().
	harnessDir := filepath.Join(dir, "harness")
	if err := os.MkdirAll(harnessDir, 0700); err != nil {
		t.Fatal(err)
	}
	// Match the version selected by the checkout being tested.
	list := exec.CommandContext(ctx, "go", "list", "-m", "-f", "{{.Version}}", "github.com/ebitengine/purego")
	list.Dir = root
	list.Env = append(os.Environ(), "GOWORK=off")
	puregoVersion := strings.TrimSpace(string(runCmd(t, list)))
	goMod := fmt.Sprintf(`module richharness

go 1.25.0

require (
	github.com/tmc/golean v0.0.0
	github.com/ebitengine/purego %s
)

replace github.com/tmc/golean => %s
`, puregoVersion, root)
	if err := os.WriteFile(filepath.Join(harnessDir, "go.mod"), []byte(goMod), 0600); err != nil {
		t.Fatal(err)
	}
	goSum, err := os.ReadFile(filepath.Join(root, "go.sum"))
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(harnessDir, "go.sum"), goSum, 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(harnessDir, "rich_gen.go"), genSrc, 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(harnessDir, "rich_harness_test.go"), []byte(richHarnessTestSrc), 0600); err != nil {
		t.Fatal(err)
	}

	oracle := tc.Command(ctx, "lake", "env", "lean", "--run", "Oracle.lean")
	oracle.Dir = dir
	outOracle := runCmd(t, oracle)
	if err := os.WriteFile(filepath.Join(harnessDir, "oracle.jsonl"), outOracle, 0600); err != nil {
		t.Fatal(err)
	}

	testCmd := exec.CommandContext(ctx, "go", "test", "-mod=readonly", "-v", "-count=1", ".")
	testCmd.Dir = harnessDir
	testCmd.Env = append(os.Environ(),
		"GOWORK=off",
		"CGO_ENABLED=0",
		"GOLEAN_RICH_LIB="+libPath,
		"GOLEAN_RICH_DIR="+dir,
	)
	out, err := testCmd.CombinedOutput()
	if err != nil {
		t.Fatalf("native rich harness failed: %v\n%s", err, out)
	}
	t.Logf("native rich harness output:\n%s", out)
}

func TestUnsupportedNative(t *testing.T) {
	requireNativeRich(t)

	ctx := t.Context()
	dir := t.TempDir()
	copyDirFiles(t, filepath.Join("testdata", "rich"), dir, []string{
		"lean-toolchain",
		"lakefile.toml",
		"Rich.lean",
		"Unsupported.lean",
	})

	tc, err := toolchain.Project(ctx, dir)
	if err != nil {
		t.Fatalf("toolchain.Project: %v", err)
	}

	buildCmd := tc.Command(ctx, "lake", "build", "Unsupported")
	buildCmd.Dir = dir
	runCmd(t, buildCmd)

	rec, err := compiler.Inspect(ctx, tc, dir, "Unsupported")
	if err != nil {
		t.Fatalf("compiler.Inspect(Unsupported): %v", err)
	}
	if _, err := bind.Generate("unsup", rec); err == nil {
		t.Fatal("bind.Generate accepted Unsupported module, want error")
	}

	var rawObj map[string]json.RawMessage
	if err := json.Unmarshal(rec.Raw, &rawObj); err != nil {
		t.Fatalf("unmarshal raw description: %v", err)
	}
	var rawExports []json.RawMessage
	if err := json.Unmarshal(rawObj["exports"], &rawExports); err != nil {
		t.Fatalf("unmarshal raw exports: %v", err)
	}
	byDecl := make(map[string]json.RawMessage, len(rawExports))
	for _, rawExp := range rawExports {
		var exp compiler.Export
		if err := json.Unmarshal(rawExp, &exp); err != nil {
			t.Fatalf("unmarshal export: %v", err)
		}
		if exp.Module == "Unsupported" {
			byDecl[exp.Decl] = rawExp
		}
	}

	wantRejects := []struct {
		decl    string
		wantSub string
	}{
		{"Unsupported.wrap64Echo", `with IR "u64"`},
		{"Unsupported.wrapStringEcho", "trivial"},
		{"Unsupported.pairWithProofEcho", "erased"},
		{"Unsupported.emptyEcho", "tagged"},
		{"Unsupported.withUSizeEcho", "usize"},
		{"Unsupported.paramEcho", "unsupported"},
		{"Unsupported.paramIndEcho", "unsupported"},
		{"Unsupported.vecEcho", "unsupported"},
		{"Unsupported.higherOrder", "unsupported"},
		{"Unsupported.nullaryVal", "nullary export"},
		{"Unsupported.exceptParam", "only as a result"},
		{"Unsupported.partialLoop", "opaque or partial"},
		{"Unsupported.opaqueVal", "is opaque"},
		{"Unsupported.unsafeVal", "is unsafe"},
	}

	for _, tc := range wantRejects {
		t.Run(tc.decl, func(t *testing.T) {
			rawExp, ok := byDecl[tc.decl]
			if !ok {
				t.Fatalf("missing export %s in Unsupported description", tc.decl)
			}
			singleExports, err := json.Marshal([]json.RawMessage{rawExp})
			if err != nil {
				t.Fatal(err)
			}
			singleObj := make(map[string]json.RawMessage, len(rawObj))
			for k, v := range rawObj {
				singleObj[k] = v
			}
			singleObj["exports"] = singleExports
			raw, err := json.Marshal(singleObj)
			if err != nil {
				t.Fatal(err)
			}
			singleRec := *rec
			singleRec.Raw = raw

			_, err = bind.Generate("unsup", &singleRec)
			if err == nil {
				t.Fatalf("bind.Generate accepted %s, want rejection", tc.decl)
			}
			if !strings.Contains(strings.ToLower(err.Error()), strings.ToLower(tc.wantSub)) {
				t.Fatalf("bind.Generate(%s) error = %q, want substring %q", tc.decl, err.Error(), tc.wantSub)
			}
		})
	}
}

func TestHelloReproducibleNative(t *testing.T) {
	requireNativeRich(t)

	ctx := t.Context()
	root := repoRoot(t)
	helloSrc := filepath.Join(root, "examples", "hello")
	dir := t.TempDir()
	copyDirFiles(t, helloSrc, dir, []string{
		"lean-toolchain",
		"lakefile.toml",
		"Hello.lean",
	})

	tc, err := toolchain.Project(ctx, dir)
	if err != nil {
		t.Fatalf("toolchain.Project: %v", err)
	}
	buildCmd := tc.Command(ctx, "lake", "build", "Hello")
	buildCmd.Dir = dir
	runCmd(t, buildCmd)

	rec, err := compiler.Inspect(ctx, tc, dir, "Hello")
	if err != nil {
		t.Fatalf("compiler.Inspect(Hello): %v", err)
	}
	got, err := bind.Generate("main", rec)
	if err != nil {
		t.Fatalf("bind.Generate(Hello): %v", err)
	}
	want, err := os.ReadFile(filepath.Join(helloSrc, "hello_gen.go"))
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, want) {
		t.Fatalf("generated Hello bindings do not match examples/hello/hello_gen.go byte-for-byte")
	}
}

const richHarnessTestSrc = `package richbind

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"math"
	"math/big"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/tmc/golean"
)

func TestMain(m *testing.M) {
	if ServeIsolatedIfRequested() {
		os.Exit(0)
	}
	os.Exit(m.Run())
}

var (
	openOnce sync.Once
	bindings *Bindings
	openErr  error
)

func getBindings(t *testing.T) *Bindings {
	t.Helper()
	openOnce.Do(func() {
		lib := os.Getenv("GOLEAN_RICH_LIB")
		dir := os.Getenv("GOLEAN_RICH_DIR")
		bindings, openErr = OpenVerified(t.Context(), lib, dir)
	})
	if openErr != nil {
		t.Fatalf("OpenVerified: %v", openErr)
	}
	return bindings
}

func u64Ptr(v uint64) *uint64 { return &v }

func TestArraysAndExceptNative(t *testing.T) {
	b := getBindings(t)
	data, err := os.ReadFile("oracle.jsonl")
	if err != nil { t.Fatal(err) }
	lines := bytes.Split(bytes.TrimSpace(data), []byte("\n"))
	if len(lines) != 33 { t.Fatalf("oracle produced %d cases", len(lines)) }
	for n, line := range lines {
		var pair [][]uint64
		if err := json.Unmarshal(line, &pair); err != nil || len(pair) != 2 || len(pair[0]) != n || len(pair[1]) != n {
			t.Fatalf("oracle case %d = %s, %v", n, line, err)
		}
		xs, want := pair[0], pair[1]
		before := slices.Clone(xs)
		got, err := b.ArrayBump(xs)
		if err != nil || !slices.Equal(got, want) || !slices.Equal(before, xs) {
			t.Fatalf("ArrayBump(%v) = %v, %v, want %v", before, got, err, want)
		}
		got, err = b.CheckedBump(xs)
		head, headErr := b.CheckedHead(xs)
		if n == 0 {
			if got != nil || err == nil || err.Error() != "empty" || head != 0 || headErr == nil || headErr.Error() != "empty λ 100%" {
				t.Fatalf("empty cases = %v, %v, %d, %v", got, err, head, headErr)
			}
		} else if err != nil || headErr != nil || !slices.Equal(got,want) || head != xs[0] {
			t.Fatalf("checked results for %v = %v, %v, %d, %v", xs, got, err, head, headErr)
		}
	}
	if got, err := b.ArrayBump(nil); err != nil || got == nil || len(got) != 0 {
		t.Fatalf("ArrayBump(nil) = %#v, %v", got, err)
	}
	in := []string{"", "α\x00β", "🦊"}
	want := []string{"🦊", "α\x00β", ""}
	for _, f := range []func([]string) ([]string,error){b.ArrayRev, b.CheckedRev} {
		if got, err := f(in); err != nil || !slices.Equal(got,want) {
			t.Fatalf("reverse = %q, %v, want %q", got, err, want)
		}
	}
	if got, err := b.CheckedRev(nil); got != nil || err == nil || err.Error() != "" {
		t.Fatalf("empty error string = %q, %v", got, err)
	}
	for range 100 {
		if got, err := b.CheckedRev([]string{"valid", "\xff"}); got != nil || err == nil {
			t.Fatalf("invalid UTF-8 = %q, %v", got, err)
		}
	}
	if got, err := b.CheckedName(in[1]); got != in[1] || err != nil {
		t.Fatalf("CheckedName = %q, %v", got, err)
	}
	if got, err := b.CheckedName(""); got != "" || err == nil || err.Error() != "missing" {
		t.Fatalf("CheckedName error = %q, %v", got, err)
	}
	data = []byte{255, 0, 1}
	got, err := b.CheckedBytes(data)
	if err != nil || !bytes.Equal(got,data) { t.Fatalf("CheckedBytes = %v, %v", got, err) }
	got[0] = 0
	if data[0] != 255 { t.Fatal("result aliases input") }
}

func TestByteArrayNative(t *testing.T) {
	b := getBindings(t)

	// Empty (nil and []byte{}) and persistent Lean ByteArray.empty.
	for _, tc := range []struct {
		name string
		in   []byte
	}{
		{"nil", nil},
		{"empty", []byte{}},
	} {
		got, err := b.BaEcho(tc.in)
		if err != nil {
			t.Fatalf("BaEcho(%s): %v", tc.name, err)
		}
		if got == nil || len(got) != 0 {
			t.Fatalf("BaEcho(%s) = %#v, want non-nil empty", tc.name, got)
		}
		n, err := b.BaLen(tc.in)
		if err != nil || n != 0 {
			t.Fatalf("BaLen(%s) = (%d, %v), want (0, nil)", tc.name, n, err)
		}
		z, err := b.BaCountZeros(tc.in)
		if err != nil || z != 0 {
			t.Fatalf("BaCountZeros(%s) = (%d, %v), want (0, nil)", tc.name, z, err)
		}
	}

	emptyOut, err := b.BaEmpty(0)
	if err != nil || emptyOut == nil || len(emptyOut) != 0 {
		t.Fatalf("BaEmpty = (%#v, %v), want non-nil empty", emptyOut, err)
	}

	// Embedded zeros inspected and transformed by Lean.
	emb := []byte{0, 1, 0, 0, 255, 0}
	echo, err := b.BaEcho(emb)
	if err != nil || !bytes.Equal(echo, emb) {
		t.Fatalf("BaEcho(emb) = (%v, %v), want %v", echo, err, emb)
	}
	if n, err := b.BaLen(emb); err != nil || n != 6 {
		t.Fatalf("BaLen(emb) = (%d, %v), want 6", n, err)
	}
	if z, err := b.BaCountZeros(emb); err != nil || z != 4 {
		t.Fatalf("BaCountZeros(emb) = (%d, %v), want 4", z, err)
	}
	xored, err := b.BaXor(emb, 0xaa)
	wantXor := []byte{0xaa, 0xab, 0xaa, 0xaa, 0x55, 0xaa}
	if err != nil || !bytes.Equal(xored, wantXor) {
		t.Fatalf("BaXor(emb, 0xaa) = (%x, %v), want %x", xored, err, wantXor)
	}

	// Append with embedded zeros.
	joined, err := b.BaAppend([]byte{0, 1, 0}, []byte{0, 2, 255, 0})
	wantJoin := []byte{0, 1, 0, 0, 2, 255, 0}
	if err != nil || !bytes.Equal(joined, wantJoin) {
		t.Fatalf("BaAppend = (%v, %v), want %v", joined, err, wantJoin)
	}

	// Large payload (1 MiB) with periodic embedded zeros.
	large := make([]byte, 1<<20)
	var wantZeros uint64
	for i := range large {
		if i%23 == 0 {
			large[i] = 0
			wantZeros++
		} else {
			v := byte((i*13 + 5) & 0xff)
			if v == 0 {
				wantZeros++
			}
			large[i] = v
		}
	}
	gotLarge, err := b.BaEcho(large)
	if err != nil || !bytes.Equal(gotLarge, large) {
		t.Fatalf("BaEcho(1MiB): err=%v, equal=%v, len=%d", err, bytes.Equal(gotLarge, large), len(gotLarge))
	}
	if n, err := b.BaLen(large); err != nil || n != uint64(len(large)) {
		t.Fatalf("BaLen(1MiB) = (%d, %v), want %d", n, err, len(large))
	}
	if z, err := b.BaCountZeros(large); err != nil || z != wantZeros {
		t.Fatalf("BaCountZeros(1MiB) = (%d, %v), want %d", z, err, wantZeros)
	}

	// Caller slice mutation after call.
	in := []byte{10, 0, 20, 30}
	out1, err := b.BaEcho(in)
	if err != nil {
		t.Fatal(err)
	}
	in[0] = 99
	out1[1] = 88
	out2, err := b.BaEcho([]byte{10, 0, 20, 30})
	if err != nil || !bytes.Equal(out2, []byte{10, 0, 20, 30}) {
		t.Fatalf("post-mutation BaEcho = (%v, %v)", out2, err)
	}

	// Multi-param error cleanup: valid ByteArray followed by invalid UTF-8 String.
	for range 500 {
		if _, err := b.BaTag([]byte{0, 1, 2, 3}, "\xff"); err == nil {
			t.Fatal("BaTag accepted invalid UTF-8")
		}
	}
	tagged, err := b.BaTag([]byte{0, 42}, "hi:")
	if err != nil || !bytes.Equal(tagged, []byte{'h', 'i', ':', 0, 42}) {
		t.Fatalf("BaTag = (%v, %v)", tagged, err)
	}

	// Repeated calls & lifetime/GC stress.
	for i := range 2500 {
		buf := []byte{byte(i), 0, byte(i >> 8), 0, byte(i ^ 0x5a)}
		got, err := b.BaXor(buf, 0x3c)
		if err != nil {
			t.Fatalf("stress iter %d: %v", i, err)
		}
		if len(got) != len(buf) || got[1] != 0x3c || got[0] != buf[0]^0x3c {
			t.Fatalf("stress iter %d: unexpected %x", i, got)
		}
		if i%500 == 0 {
			runtime.GC()
		}
	}
}

func TestOptionUInt64Native(t *testing.T) {
	b := getBindings(t)

	// None vs Some 0 vs Some MaxUint64 round-trips.
	if got, err := b.OptEcho(nil); err != nil || got != nil {
		t.Fatalf("OptEcho(nil) = (%v, %v), want (nil, nil)", got, err)
	}
	if got, err := b.OptNone(0); err != nil || got != nil {
		t.Fatalf("OptNone(0) = (%v, %v), want (nil, nil)", got, err)
	}
	for _, v := range []uint64{0, 1, 42, 1<<63 - 1, 1 << 63, math.MaxUint64 - 1, math.MaxUint64} {
		got, err := b.OptEcho(u64Ptr(v))
		if err != nil || got == nil || *got != v {
			t.Fatalf("OptEcho(%d) = (%v, %v), want %d", v, got, err, v)
		}
		mk, err := b.OptSome(v)
		if err != nil || mk == nil || *mk != v {
			t.Fatalf("OptSome(%d) = (%v, %v), want %d", v, mk, err, v)
		}
	}

	// incOpt distinguishes None from Some 0 and wraps MaxUint64 -> 0.
	if got, err := b.OptInc(nil); err != nil || got != nil {
		t.Fatalf("OptInc(nil) = (%v, %v), want (nil, nil)", got, err)
	}
	if got, err := b.OptInc(u64Ptr(0)); err != nil || got == nil || *got != 1 {
		t.Fatalf("OptInc(0) = (%v, %v), want Some 1", got, err)
	}
	if got, err := b.OptInc(u64Ptr(math.MaxUint64)); err != nil || got == nil || *got != 0 {
		t.Fatalf("OptInc(MaxUint64) = (%v, %v), want Some 0", got, err)
	}

	// unwrapOr distinguishes None from Some 0.
	if got, err := b.OptUnwrapOr(nil, 99); err != nil || got != 99 {
		t.Fatalf("OptUnwrapOr(nil, 99) = (%d, %v), want 99", got, err)
	}
	if got, err := b.OptUnwrapOr(u64Ptr(0), 99); err != nil || got != 0 {
		t.Fatalf("OptUnwrapOr(Some 0, 99) = (%d, %v), want 0", got, err)
	}

	// Two-option argument ownership.
	if got, err := b.OptAdd(nil, u64Ptr(7)); err != nil || got != nil {
		t.Fatalf("OptAdd(nil, 7) = (%v, %v), want nil", got, err)
	}
	if got, err := b.OptAdd(u64Ptr(7), nil); err != nil || got != nil {
		t.Fatalf("OptAdd(7, nil) = (%v, %v), want nil", got, err)
	}
	if got, err := b.OptAdd(u64Ptr(0), u64Ptr(0)); err != nil || got == nil || *got != 0 {
		t.Fatalf("OptAdd(0, 0) = (%v, %v), want Some 0", got, err)
	}
	if got, err := b.OptAdd(u64Ptr(19), u64Ptr(23)); err != nil || got == nil || *got != 42 {
		t.Fatalf("OptAdd(19, 23) = (%v, %v), want Some 42", got, err)
	}

	// Repeated calls & lifetime/GC stress.
	for i := range 2500 {
		if i%3 == 0 {
			if got, err := b.OptInc(nil); err != nil || got != nil {
				t.Fatalf("stress nil iter %d: (%v, %v)", i, got, err)
			}
		} else {
			v := uint64(i) * 0x9e3779b97f4a7c15
			got, err := b.OptInc(u64Ptr(v))
			if err != nil || got == nil || *got != v+1 {
				t.Fatalf("stress some iter %d: (%v, %v), want %d", i, got, err, v+1)
			}
		}
		if i%500 == 0 {
			runtime.GC()
		}
	}
}

func TestScalarStructsNative(t *testing.T) {
	b := getBindings(t)

	// Uniform Pair64: zero, boundaries, swap, sum, add.
	pairs := []Pair64{
		{},
		{A: 0, B: math.MaxUint64},
		{A: math.MaxUint64, B: 0},
		{A: math.MaxUint64, B: math.MaxUint64},
		{A: 0x0123456789abcdef, B: 0xfedcba9876543210},
	}
	for _, p := range pairs {
		got, err := b.Pair64Echo(p)
		if err != nil || got != p {
			t.Fatalf("Pair64Echo(%+v) = (%+v, %v)", p, got, err)
		}
		swapped, err := b.Pair64Swap(p)
		wantSwap := Pair64{A: p.B, B: p.A}
		if err != nil || swapped != wantSwap {
			t.Fatalf("Pair64Swap(%+v) = (%+v, %v), want %+v", p, swapped, err, wantSwap)
		}
		sum, err := b.Pair64Sum(p)
		if err != nil || sum != p.A+p.B {
			t.Fatalf("Pair64Sum(%+v) = (%d, %v), want %d", p, sum, err, p.A+p.B)
		}
	}
	added, err := b.Pair64Add(Pair64{A: math.MaxUint64, B: 10}, Pair64{A: 2, B: 32})
	if err != nil || added != (Pair64{A: 1, B: 42}) {
		t.Fatalf("Pair64Add = (%+v, %v)", added, err)
	}

	// Mixed out-of-size-order Packet: verifies exact descending-size offsets.
	packets := []Packet{
		{},
		{Tag: 0xff, Ok: true, Seq: 0xffff, Id: 0xffffffff, Payload: math.MaxUint64},
		{Tag: 0x12, Ok: true, Seq: 0x3456, Id: 0x789abcde, Payload: 0x1122334455667788},
		{Tag: 0x80, Ok: false, Seq: 0x0001, Id: 0x00000002, Payload: 0x0000000000000003},
	}
	for _, p := range packets {
		echo, err := b.PacketEcho(p)
		if err != nil || echo != p {
			t.Fatalf("PacketEcho(%+v) = (%+v, %v)", p, echo, err)
		}
		mut, err := b.PacketMutate(p)
		wantMut := Packet{
			Tag:     p.Tag + 1,
			Ok:      !p.Ok,
			Seq:     p.Seq + 2,
			Id:      p.Id + 3,
			Payload: p.Payload + 4,
		}
		if err != nil || mut != wantMut {
			t.Fatalf("PacketMutate(%+v) = (%+v, %v), want %+v", p, mut, err, wantMut)
		}
		var okBit uint64
		if p.Ok {
			okBit = 1
		}
		wantSum := p.Payload + uint64(p.Id)*1000 + uint64(p.Seq)*100 + uint64(p.Tag)*10 + okBit
		gotSum, err := b.PacketChecksum(p)
		if err != nil || gotSum != wantSum {
			t.Fatalf("PacketChecksum(%+v) = (%d, %v), want %d", p, gotSum, err, wantSum)
		}
	}

	// Non-8-byte-multiple scalar payload (ssize=6): Flags.
	for _, f := range []Flags{
		{},
		{Enabled: true, Level: 0xff, Code: math.MaxUint32},
		{Enabled: false, Level: 0xa5, Code: 0x12345678},
	} {
		got, err := b.FlagsFlip(f)
		want := Flags{Enabled: !f.Enabled, Level: f.Level ^ 0xff, Code: f.Code + 1}
		if err != nil || got != want {
			t.Fatalf("FlagsFlip(%+v) = (%+v, %v), want %+v", f, got, err, want)
		}
	}

	// Repeated calls & lifetime/GC stress.
	for i := range 2500 {
		p := Packet{
			Tag:     uint8(i),
			Ok:      i%2 == 0,
			Seq:     uint16(i * 3),
			Id:      uint32(i * 7),
			Payload: uint64(i) * 11,
		}
		got, err := b.PacketMutate(p)
		if err != nil {
			t.Fatalf("stress iter %d: %v", i, err)
		}
		if got.Tag != p.Tag+1 || got.Ok != !p.Ok || got.Seq != p.Seq+2 || got.Id != p.Id+3 || got.Payload != p.Payload+4 {
			t.Fatalf("stress iter %d: got %+v", i, got)
		}
		if i%500 == 0 {
			runtime.GC()
		}
	}
}

func TestR2TypesAndIOAndIsolatedNative(t *testing.T) {
	b := getBindings(t)

	// Signed fixed-width and floats.
	if got, err := b.SignedSum(-5, -300, -70000, 100000); err != nil || got != 29695 {
		t.Fatalf("SignedSum = (%d, %v)", got, err)
	}
	if got, err := b.FloatAdd(1.5, -0.25); err != nil || got != 1.25 {
		t.Fatalf("FloatAdd = (%v, %v)", got, err)
	}
	if got, err := b.Float32Add(2.5, -0.5); err != nil || got != 2.0 {
		t.Fatalf("Float32Add = (%v, %v)", got, err)
	}

	// Arbitrary-precision Nat and Int.
	bigA, _ := new(big.Int).SetString("1234567890123456789012345678901234567890", 10)
	bigB, _ := new(big.Int).SetString("9876543210987654321098765432109876543210", 10)
	wantNat := new(big.Int).Add(bigA, bigB)
	if got, err := b.NatAdd(bigA, bigB); err != nil || got.Cmp(wantNat) != 0 {
		t.Fatalf("NatAdd = (%v, %v), want %v", got, err, wantNat)
	}
	negA := new(big.Int).Neg(bigA)
	wantInt := new(big.Int).Sub(negA, bigB)
	if got, err := b.IntSub(negA, bigB); err != nil || got.Cmp(wantInt) != 0 {
		t.Fatalf("IntSub = (%v, %v), want %v", got, err, wantInt)
	}

	// Option String / UInt32 and Array UInt32 / Bool / Nested.
	s := "hello"
	if got, err := b.OptStr(&s); err != nil || got == nil || *got != s {
		t.Fatalf("OptStr(&s) = (%v, %v)", got, err)
	}
	if got, err := b.OptStr(nil); err != nil || got != nil {
		t.Fatalf("OptStr(nil) = (%v, %v)", got, err)
	}
	u32 := uint32(123456)
	if got, err := b.OptU32(&u32); err != nil || got == nil || *got != u32 {
		t.Fatalf("OptU32 = (%v, %v)", got, err)
	}
	if got, err := b.ArrayU32([]uint32{1, 2, 0xffffffff}); err != nil || !slices.Equal(got, []uint32{2, 3, 0}) {
		t.Fatalf("ArrayU32 = (%v, %v)", got, err)
	}
	if got, err := b.ArrayBool([]bool{true, false, true}); err != nil || !slices.Equal(got, []bool{false, true, false}) {
		t.Fatalf("ArrayBool = (%v, %v)", got, err)
	}
	if got, err := b.ArrayNested([][]uint64{{1, 2}, {3}}); err != nil || len(got) != 2 || !slices.Equal(got[0], []uint64{3}) || !slices.Equal(got[1], []uint64{1, 2}) {
		t.Fatalf("ArrayNested = (%v, %v)", got, err)
	}

	// List, Prod, Sum.
	if got, err := b.ListRev([]string{"a", "b", "c"}); err != nil || !slices.Equal(got, []string{"c", "b", "a"}) {
		t.Fatalf("ListRev = (%v, %v)", got, err)
	}
	lp, err := b.ListProd([]Prod_UInt64_Bool{{Fst: 10, Snd: true}, {Fst: 20, Snd: false}})
	if err != nil || len(lp) != 2 || lp[0] != (Prod_UInt64_Bool{Fst: 11, Snd: false}) || lp[1] != (Prod_UInt64_Bool{Fst: 21, Snd: true}) {
		t.Fatalf("ListProd = (%v, %v)", lp, err)
	}
	sf1, err := b.SumFlip(Sum_UInt64_String{IsRight: false, Inl: 42})
	if err != nil || !sf1.IsRight || sf1.Inr != 42 {
		t.Fatalf("SumFlip(inl) = (%+v, %v)", sf1, err)
	}
	sf2, err := b.SumFlip(Sum_UInt64_String{IsRight: true, Inr: "abc"})
	if err != nil || sf2.IsRight || sf2.Inl != "abc" {
		t.Fatalf("SumFlip(inr) = (%+v, %v)", sf2, err)
	}

	// Non-String Except.
	if got, err := b.ExceptCode(7); err != nil || got != "code:7" {
		t.Fatalf("ExceptCode(7) = (%q, %v)", got, err)
	}
	if _, err := b.ExceptCode(0); err == nil {
		t.Fatal("ExceptCode(0) succeeded, want *ExceptError[uint64]")
	} else {
		var ee *ExceptError[uint64]
		if !errors.As(err, &ee) || ee.Value != 404 {
			t.Fatalf("ExceptCode(0) err = %T %v, want *ExceptError[uint64]{404}", err, err)
		}
	}

	// IO results (elided void RealWorld param, boxed scalar/string/unit results, IO.Error).
	if got, err := b.IoInc(9); err != nil || got != 10 {
		t.Fatalf("IoInc(9) = (%d, %v)", got, err)
	}
	if got, err := b.IoConst(); err != nil || got != 77 {
		t.Fatalf("IoConst() = (%d, %v)", got, err)
	}
	if got, err := b.IoGreet("world"); err != nil || got != "hello world" {
		t.Fatalf("IoGreet = (%q, %v)", got, err)
	}
	if _, err := b.IoGreet(""); err == nil {
		t.Fatal("IoGreet empty succeeded, want *lean.Error")
	} else {
		var le *lean.Error
		if !errors.As(err, &le) || !strings.Contains(le.Message, "empty name") {
			t.Fatalf("IoGreet error = %v", err)
		}
	}
	if err := b.IoNoop(true); err != nil {
		t.Fatalf("IoNoop(true) = %v", err)
	}
	if err := b.IoNoop(false); err == nil {
		t.Fatal("IoNoop(false) = nil, want error")
	}

	// Nested structure + enum + multi-ctor + recursive inductive.
	if got, err := b.ColorNext(ColorRed); err != nil || got != ColorGreen {
		t.Fatalf("ColorNext = (%v, %v)", got, err)
	}
	if _, err := b.ColorNext(Color(99)); err == nil {
		t.Fatal("ColorNext(99) accepted invalid enum")
	}
	outerIn := Outer{
		Inner: Inner{Tag: 7, Label: "hdr"},
		Count: 5,
		Ok:    true,
		Ratio: 2.5,
		Color: ColorBlue,
	}
	outerOut, err := b.OuterEcho(outerIn)
	wantOuter := Outer{
		Inner: Inner{Tag: 8, Label: "hdr"},
		Count: 15,
		Ok:    false,
		Ratio: 2.5,
		Color: ColorBlue,
	}
	if err != nil || outerOut != wantOuter {
		t.Fatalf("OuterEcho = (%+v, %v), want %+v", outerOut, err, wantOuter)
	}
	for _, c := range []Choice{ChoiceLeft{V: 123}, ChoiceRight{V: 45}, ChoiceEmpty{}} {
		got, err := b.ChoiceEcho(c)
		if err != nil || got != c {
			t.Fatalf("ChoiceEcho(%#v) = (%#v, %v)", c, got, err)
		}
	}
	chain := ChainCons{Head: 10, Tail: ChainCons{Head: 20, Tail: ChainNil{}}}
	if sum, err := b.ChainSum(chain); err != nil || sum != 30 {
		t.Fatalf("ChainSum = (%d, %v)", sum, err)
	}
	if echo, err := b.ChainEcho(chain); err != nil || echo != chain {
		t.Fatalf("ChainEcho = (%#v, %v)", echo, err)
	}

	// Direct panic returns default value without Go error (documented contract).
	if got, err := b.PanicGet([]uint64{42}, big.NewInt(5)); err != nil || got != 0 {
		t.Fatalf("direct PanicGet = (%d, %v), want (0, nil)", got, err)
	}

	// VerifyLibrary negative tests: stale .olean and mismatched ABI.
	lib := os.Getenv("GOLEAN_RICH_LIB")
	dir := os.Getenv("GOLEAN_RICH_DIR")
	if err := VerifyLibrary(t.Context(), lib, dir); err != nil {
		t.Fatalf("VerifyLibrary(fresh): %v", err)
	}
	future := time.Now().Add(2 * time.Minute)
	olean := filepath.Join(dir, ".lake", "build", "lib", "lean", "Rich.olean")
	if err := os.Chtimes(olean, future, future); err != nil {
		t.Fatal(err)
	}
	if err := VerifyLibrary(t.Context(), lib, dir); !errors.Is(err, ErrStaleLibrary) {
		t.Fatalf("VerifyLibrary(stale) = %v, want ErrStaleLibrary", err)
	}

	// Isolated worker tests: normal calls, Except, IO, panic detection, and cancellation.
	iso, err := OpenIsolated(t.Context(), lib)
	if err != nil {
		t.Fatalf("OpenIsolated: %v", err)
	}
	defer iso.Close()

	if got, err := iso.NatAdd(t.Context(), bigA, bigB); err != nil || got.Cmp(wantNat) != 0 {
		t.Fatalf("iso.NatAdd = (%v, %v)", got, err)
	}
	if got, err := iso.FloatAdd(t.Context(), math.NaN(), 1.0); err != nil || !math.IsNaN(got) {
		t.Fatalf("iso.FloatAdd(NaN) = (%v, %v)", got, err)
	}
	if got, err := iso.ChainEcho(t.Context(), chain); err != nil || got != chain {
		t.Fatalf("iso.ChainEcho = (%#v, %v)", got, err)
	}
	if _, err := iso.ExceptCode(t.Context(), 0); err == nil {
		t.Fatal("iso.ExceptCode(0) succeeded, want error")
	} else {
		var ee *ExceptError[uint64]
		if !errors.As(err, &ee) || ee.Value != 404 {
			t.Fatalf("iso.ExceptCode(0) = %v", err)
		}
	}
	if _, err := iso.IoGreet(t.Context(), ""); err == nil {
		t.Fatal("iso.IoGreet empty succeeded, want error")
	} else {
		var le *lean.Error
		if !errors.As(err, &le) {
			t.Fatalf("iso.IoGreet error = %T %v", err, err)
		}
	}
	// Worker stays alive after normal Except/IO errors; now trigger a Lean panic.
	if _, err := iso.PanicGet(t.Context(), []uint64{42}, big.NewInt(5)); err == nil {
		t.Fatal("iso.PanicGet out of bounds succeeded, want *lean.IsolatedCallError")
	} else {
		var ice *lean.IsolatedCallError
		if !errors.As(err, &ice) || ice.Symbol != "rich_panic_get" {
			t.Fatalf("iso.PanicGet err = %T %v, want *lean.IsolatedCallError", err, err)
		}
	}

	// Context cancellation kills child process group promptly.
	iso2, err := OpenIsolated(t.Context(), lib)
	if err != nil {
		t.Fatalf("OpenIsolated(2): %v", err)
	}
	defer iso2.Close()
	cctx, cancel := context.WithTimeout(t.Context(), 50*time.Millisecond)
	defer cancel()
	_, err = iso2.Spin(cctx, 50_000_000_000)
	if !errors.Is(err, context.DeadlineExceeded) && !errors.Is(err, context.Canceled) {
		t.Fatalf("iso2.Spin cancel err = %v, want DeadlineExceeded/Canceled", err)
	}
}
`
