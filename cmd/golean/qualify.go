package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"go/parser"
	"go/token"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"time"

	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/environment"
	"github.com/tmc/golean/internal/bind"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/liblean"
	"github.com/tmc/golean/replay"
	"github.com/tmc/golean/toolchain"
)

const defaultQualifyReleases = "v4.29.1,v4.34.0,v4.36.0,v4.37.1"

var qualifyReleasePattern = regexp.MustCompile(`^v4\.[0-9]+\.[0-9]+(-rc[0-9]+)?$`)

type qualifyReport struct {
	Platform   string           `json:"platform"`
	GOOS       string           `json:"goos"`
	GOARCH     string           `json:"goarch"`
	Bindings   string           `json:"bindings"`
	NativeFlag bool             `json:"native_requested"`
	Passed     bool             `json:"passed"`
	Releases   []qualifyRelease `json:"releases"`
	DurationMs int64            `json:"duration_ms"`
}

type qualifyRelease struct {
	Release            string              `json:"release"`
	Platform           string              `json:"platform"`
	Revision           string              `json:"revision,omitempty"`
	SubprocessPassed   bool                `json:"subprocess_passed"`
	SubprocessError    string              `json:"subprocess_error,omitempty"`
	ProfileChecked     bool                `json:"profile_checked,omitempty"`
	RuntimeChecked     bool                `json:"runtime_checked,omitempty"`
	RuntimeSHA256      string              `json:"runtime_sha256,omitempty"`
	NativeExecuted     bool                `json:"native_executed"`
	NativePassed       bool                `json:"native_passed,omitempty"`
	NativeReason       string              `json:"native_reason,omitempty"`
	DifferentialChecks []differentialCheck `json:"differential_checks"`
	DurationMs         int64               `json:"duration_ms"`
}

type differentialCheck struct {
	Name       string `json:"name"`
	Passed     bool   `json:"passed"`
	Skipped    bool   `json:"skipped,omitempty"`
	Detail     string `json:"detail,omitempty"`
	DurationMs int64  `json:"duration_ms"`
}

const qualifyLeanSource = `namespace Qualify

@[export qualify_add]
def add (a b : UInt64) : UInt64 := a + b

@[export qualify_greet]
def greet (s : String) : String := "hello, " ++ s

theorem add_comm_nat (a b : Nat) : a + b = b + a := Nat.add_comm a b

theorem add_zero_nat (n : Nat) : n + 0 = n := Nat.add_zero n

end Qualify
`

// runQualify runs automated Lean release qualification and differential checks.
func runQualify(args []string, stdout, stderr io.Writer) error {
	return runQualifyContext(context.Background(), args, stdout, stderr)
}

func runQualifyContext(ctx context.Context, args []string, stdout, stderr io.Writer) error {
	fs := flag.NewFlagSet("qualify", flag.ContinueOnError)
	fs.SetOutput(stderr)
	releasesFlag := fs.String("releases", defaultQualifyReleases, "comma-separated Lean releases to qualify")
	nativeFlag := fs.Bool("native", false, "run native checks where executable on current OS/arch")
	jsonFlag := fs.Bool("json", false, "emit deterministic JSON report")
	dirFlag := fs.String("dir", ".", "repository root for native test verification")
	if err := fs.Parse(args); err != nil {
		return err
	}
	if fs.NArg() > 0 {
		return fmt.Errorf("unexpected arguments: %s", strings.Join(fs.Args(), " "))
	}
	releases, err := parseQualifyReleases(*releasesFlag)
	if err != nil {
		return err
	}

	start := time.Now()
	report := qualifyReport{
		Platform:   runtime.GOOS + "-" + runtime.GOARCH,
		GOOS:       runtime.GOOS,
		GOARCH:     runtime.GOARCH,
		Bindings:   liblean.HeaderRelease,
		NativeFlag: *nativeFlag,
		Passed:     true,
		Releases:   make([]qualifyRelease, 0, len(releases)),
	}

	var repoRoot string
	if *nativeFlag {
		repoRoot, _ = findQualifyRepoRoot(*dirFlag)
	}

	for _, rel := range releases {
		res := qualifyOneRelease(ctx, rel, *nativeFlag, repoRoot)
		if !res.SubprocessPassed {
			report.Passed = false
		}
		for _, dc := range res.DifferentialChecks {
			if !dc.Skipped && !dc.Passed {
				report.Passed = false
			}
		}
		if res.NativeExecuted && !res.NativePassed {
			report.Passed = false
		}
		report.Releases = append(report.Releases, res)
	}
	report.DurationMs = time.Since(start).Milliseconds()

	if *jsonFlag {
		enc := json.NewEncoder(stdout)
		enc.SetIndent("", "  ")
		if err := enc.Encode(report); err != nil {
			return err
		}
	} else {
		writeQualifyText(stdout, report)
	}

	if !report.Passed {
		return errors.New("qualification failed")
	}
	return nil
}

func parseQualifyReleases(raw string) ([]string, error) {
	var out []string
	seen := make(map[string]bool)
	for part := range strings.SplitSeq(raw, ",") {
		rel := strings.TrimSpace(part)
		if rel == "" {
			continue
		}
		if !qualifyReleasePattern.MatchString(rel) {
			return nil, fmt.Errorf("invalid release %q", rel)
		}
		if !seen[rel] {
			seen[rel] = true
			out = append(out, rel)
		}
	}
	if len(out) == 0 {
		return nil, errors.New("no releases specified")
	}
	return out, nil
}

func findQualifyRepoRoot(start string) (string, error) {
	dir, err := filepath.Abs(start)
	if err != nil {
		return "", err
	}
	for {
		_, modErr := os.Stat(filepath.Join(dir, "go.mod"))
		_, surfErr := os.Stat(filepath.Join(dir, "liblean", "surface.json"))
		if modErr == nil && surfErr == nil {
			return dir, nil
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return "", errors.New("golean repo root not found")
		}
		dir = parent
	}
}

func qualifyOneRelease(ctx context.Context, rel string, wantNative bool, repoRoot string) (res qualifyRelease) {
	start := time.Now()
	res = qualifyRelease{
		Release:            rel,
		Platform:           runtime.GOOS + "-" + runtime.GOARCH,
		NativeExecuted:     false,
		DifferentialChecks: []differentialCheck{},
	}
	defer func() {
		res.DurationMs = time.Since(start).Milliseconds()
	}()

	if !wantNative {
		res.NativeReason = "native checks not requested (-native=false)"
	}

	projDir, err := os.MkdirTemp("", "golean-qualify-*")
	if err != nil {
		res.SubprocessError = err.Error()
		return res
	}
	defer os.RemoveAll(projDir)

	if err := writeQualifyProject(projDir, rel); err != nil {
		res.SubprocessError = err.Error()
		return res
	}

	tc, err := toolchain.Subprocess(ctx, projDir)
	if err != nil {
		res.SubprocessError = err.Error()
		return res
	}
	res.Revision = tc.Profile.Revision

	if err := lake.Check(ctx, tc, projDir); err != nil {
		res.SubprocessError = fmt.Sprintf("lake check: %v", err)
		return res
	}
	if out, err := lake.Command(ctx, tc, projDir, "build", "Qualify").CombinedOutput(); err != nil {
		res.SubprocessError = fmt.Sprintf("lake build: %v: %s", err, strings.TrimSpace(string(out)))
		return res
	}
	res.SubprocessPassed = true

	envCheck, evalCheck := runEnvAndEvalDifferentialChecks(ctx, tc, projDir)
	compCheck, compRec := runCompilerDifferentialCheck(ctx, tc, projDir)
	res.DifferentialChecks = append(res.DifferentialChecks,
		envCheck,
		compCheck,
		runBindDifferentialCheck(ctx, tc, projDir, compRec),
		runReplayDifferentialCheck(ctx, tc, projDir),
		evalCheck,
	)

	if wantNative {
		runNativeQualification(ctx, rel, repoRoot, &res)
	}
	return res
}

func writeQualifyProject(dir, rel string) error {
	files := map[string]string{
		"lean-toolchain": "leanprover/lean4:" + rel + "\n",
		"lakefile.toml":  "name = \"qualify\"\ndefaultTargets = [\"Qualify\"]\n\n[[lean_lib]]\nname = \"Qualify\"\n",
		"Qualify.lean":   qualifyLeanSource,
	}
	for name, content := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(content), 0600); err != nil {
			return err
		}
	}
	return nil
}

func runEnvAndEvalDifferentialChecks(ctx context.Context, tc toolchain.Toolchain, projDir string) (envCheck differentialCheck, evalCheck differentialCheck) {
	start := time.Now()
	envCheck = differentialCheck{Name: "environment_oracle"}
	evalCheck = differentialCheck{Name: "lean_eval_oracle"}
	defer func() {
		elapsed := time.Since(start).Milliseconds()
		if envCheck.DurationMs == 0 {
			envCheck.DurationMs = elapsed
		}
		if evalCheck.DurationMs == 0 {
			evalCheck.DurationMs = elapsed
		}
	}()

	rows, err := environment.InspectWithToolchain(ctx, tc, projDir, "Qualify")
	if err != nil {
		envCheck.Detail = err.Error()
		evalCheck = runLeanEvalOracleCheck(ctx, tc, projDir)
		return envCheck, evalCheck
	}

	byName := make(map[string]environment.Inspection, len(rows))
	for _, r := range rows {
		byName[r.Name] = r
	}
	wantNames := []string{"Qualify.add", "Qualify.add_comm_nat", "Qualify.add_zero_nat", "Qualify.greet"}
	for _, name := range wantNames {
		r, ok := byName[name]
		if !ok {
			envCheck.Detail = fmt.Sprintf("missing declaration %s", name)
			evalCheck = runLeanEvalOracleCheck(ctx, tc, projDir)
			return envCheck, evalCheck
		}
		if r.CanonicalTypeHash == "" || r.ExactTypeHash == "" {
			envCheck.Detail = fmt.Sprintf("%s missing statement hash", name)
			evalCheck = runLeanEvalOracleCheck(ctx, tc, projDir)
			return envCheck, evalCheck
		}
		if (name == "Qualify.add_comm_nat" || name == "Qualify.add_zero_nat") && len(r.Axioms) != 0 {
			envCheck.Detail = fmt.Sprintf("%s unexpectedly uses axioms %v", name, r.Axioms)
			evalCheck = runLeanEvalOracleCheck(ctx, tc, projDir)
			return envCheck, evalCheck
		}
	}

	// Cross-check environment declarations and evaluate functions/axioms in a
	// single Lean process to avoid a redundant cold Lean startup per release.
	oracleStart := time.Now()
	oracleSrc := `import Qualify
import Lean
open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  for n in [` + "`Qualify.add, `Qualify.greet, `Qualify.add_comm_nat, `Qualify.add_zero_nat" + `] do
    let some ci := env.find? n | throwError s!"missing {n}"
    let kind := match ci with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "def"
      | _ => "other"
    IO.println s!"ORACLE:{n}:{kind}"
#eval Qualify.add 19 23
#eval Qualify.greet "Go"
#print axioms Qualify.add_comm_nat
`
	cmd := lake.Command(ctx, tc, projDir, "env", "lean", "--stdin")
	cmd.Stdin = strings.NewReader(oracleSrc)
	out, err := cmd.CombinedOutput()
	oracleElapsed := time.Since(oracleStart).Milliseconds()
	evalCheck.DurationMs = oracleElapsed
	if err != nil {
		msg := fmt.Sprintf("lean oracle: %v: %s", err, strings.TrimSpace(string(out)))
		envCheck.Detail = msg
		evalCheck.Detail = msg
		return envCheck, evalCheck
	}
	text := string(out)

	envOK := true
	for _, want := range []string{
		"ORACLE:Qualify.add:def",
		"ORACLE:Qualify.greet:def",
		"ORACLE:Qualify.add_comm_nat:theorem",
		"ORACLE:Qualify.add_zero_nat:theorem",
	} {
		if !strings.Contains(text, want) {
			envCheck.Detail = fmt.Sprintf("lean oracle missing %q in:\n%s", want, text)
			envOK = false
			break
		}
	}
	if envOK && (byName["Qualify.add_comm_nat"].Kind != "theorem" || byName["Qualify.add"].Kind != "def") {
		envCheck.Detail = fmt.Sprintf("kind mismatch: add=%s add_comm_nat=%s", byName["Qualify.add"].Kind, byName["Qualify.add_comm_nat"].Kind)
		envOK = false
	}
	if envOK {
		envCheck.Passed = true
		envCheck.Detail = fmt.Sprintf("verified %d declarations against Lean kernel oracle", len(rows))
	}

	if !strings.Contains(text, "42") || !strings.Contains(text, `"hello, Go"`) {
		evalCheck.Detail = fmt.Sprintf("unexpected eval output:\n%s", text)
	} else if !strings.Contains(text, "does not depend on any axioms") {
		evalCheck.Detail = fmt.Sprintf("unexpected axiom output:\n%s", text)
	} else {
		evalCheck.Passed = true
		evalCheck.Detail = "Lean evaluator and #print axioms matched"
	}
	return envCheck, evalCheck
}

func runCompilerDifferentialCheck(ctx context.Context, tc toolchain.Toolchain, projDir string) (c differentialCheck, rec *compiler.Record) {
	start := time.Now()
	c = differentialCheck{Name: "compiler_oracle"}
	defer func() { c.DurationMs = time.Since(start).Milliseconds() }()

	var err error
	rec, err = compiler.Inspect(ctx, tc, projDir, "Qualify")
	if err != nil {
		c.Detail = fmt.Sprintf("compiler.Inspect: %v", err)
		return c, nil
	}
	desc, err := rec.Decode()
	if err != nil {
		c.Detail = fmt.Sprintf("record.Decode: %v", err)
		return c, rec
	}
	var exportNames []string
	for _, e := range desc.Exports {
		exportNames = append(exportNames, e.Export)
	}
	slices.Sort(exportNames)
	if !slices.Contains(exportNames, "qualify_add") || !slices.Contains(exportNames, "qualify_greet") {
		c.Detail = fmt.Sprintf("missing expected exports in %v", exportNames)
		return c, rec
	}
	for _, ax := range desc.Axioms {
		for _, a := range ax.Axioms {
			switch a {
			case "propext", "Classical.choice", "Quot.sound":
			default:
				c.Detail = fmt.Sprintf("export %s reported non-core axiom %q", ax.Decl, a)
				return c, rec
			}
		}
	}

	c.Passed = true
	c.Detail = fmt.Sprintf("decoded %d exports against compiler driver", len(desc.Exports))
	return c, rec
}

func runBindDifferentialCheck(ctx context.Context, tc toolchain.Toolchain, projDir string, rec *compiler.Record) (c differentialCheck) {
	start := time.Now()
	c = differentialCheck{Name: "bind_codegen"}
	defer func() { c.DurationMs = time.Since(start).Milliseconds() }()

	if tc.Profile.Release != liblean.HeaderRelease {
		c.Skipped = true
		c.Detail = fmt.Sprintf("bind targets %s, not %s", liblean.HeaderRelease, tc.Profile.Release)
		return c
	}

	if rec == nil {
		var err error
		rec, err = compiler.Inspect(ctx, tc, projDir, "Qualify")
		if err != nil {
			c.Detail = fmt.Sprintf("compiler.Inspect: %v", err)
			return c
		}
	}
	src, err := bind.Generate("qualify", rec)
	if err != nil {
		c.Detail = fmt.Sprintf("bind.Generate: %v", err)
		return c
	}
	fset := token.NewFileSet()
	if _, err := parser.ParseFile(fset, "qualify_gen.go", src, 0); err != nil {
		c.Detail = fmt.Sprintf("generated Go parse failed: %v", err)
		return c
	}
	code := string(src)
	if !strings.Contains(code, "b.Add = func(") || !strings.Contains(code, "b.Greet = func(") {
		c.Detail = "generated bindings missing Add or Greet field"
		return c
	}

	c.Passed = true
	c.Detail = fmt.Sprintf("generated and parsed %d bytes of Go bindings", len(src))
	return c
}

func runReplayDifferentialCheck(ctx context.Context, tc toolchain.Toolchain, projDir string) (c differentialCheck) {
	start := time.Now()
	c = differentialCheck{Name: "replay_leanchecker"}
	defer func() { c.DurationMs = time.Since(start).Milliseconds() }()

	p := replay.Project{
		Dir:      projDir,
		Revision: tc.Profile.Revision,
		Env:      tc.Command(ctx, "lean").Env,
	}
	res, err := p.Leanchecker(ctx, projDir, "Qualify")
	if res.Status == replay.Missing {
		c.Skipped = true
		c.Detail = res.Detail
		return c
	}
	if err != nil || res.Status != replay.Passed {
		c.Detail = fmt.Sprintf("status=%s err=%v", res.Status, err)
		return c
	}
	c.Passed = true
	c.Detail = fmt.Sprintf("leanchecker verified %d module(s)", res.Modules)
	return c
}

func runLeanEvalOracleCheck(ctx context.Context, tc toolchain.Toolchain, projDir string) (c differentialCheck) {
	start := time.Now()
	c = differentialCheck{Name: "lean_eval_oracle"}
	defer func() { c.DurationMs = time.Since(start).Milliseconds() }()

	src := `import Qualify
#eval Qualify.add 19 23
#eval Qualify.greet "Go"
#print axioms Qualify.add_comm_nat
`
	cmd := lake.Command(ctx, tc, projDir, "env", "lean", "--stdin")
	cmd.Stdin = strings.NewReader(src)
	out, err := cmd.CombinedOutput()
	if err != nil {
		c.Detail = fmt.Sprintf("lean eval: %v: %s", err, strings.TrimSpace(string(out)))
		return c
	}
	text := string(out)
	if !strings.Contains(text, "42") || !strings.Contains(text, `"hello, Go"`) {
		c.Detail = fmt.Sprintf("unexpected eval output:\n%s", text)
		return c
	}
	if !strings.Contains(text, "does not depend on any axioms") {
		c.Detail = fmt.Sprintf("unexpected axiom output:\n%s", text)
		return c
	}
	c.Passed = true
	c.Detail = "Lean evaluator and #print axioms matched"
	return c
}

func runNativeQualification(ctx context.Context, rel, repoRoot string, res *qualifyRelease) {
	tc, err := toolchain.Open(ctx, rel)
	if err != nil {
		res.NativeExecuted = false
		res.NativeReason = fmt.Sprintf("no native profile for %s on %s: %v", rel, res.Platform, err)
		return
	}
	res.ProfileChecked = true

	sum, err := tc.CheckRuntime()
	res.RuntimeSHA256 = sum
	if err != nil {
		res.NativeExecuted = false
		res.NativeReason = fmt.Sprintf("runtime digest check failed: %v", err)
		return
	}
	res.RuntimeChecked = true

	if rel != liblean.HeaderRelease {
		res.NativeExecuted = false
		res.NativeReason = fmt.Sprintf("liblean bindings are generated for %s, not %s", liblean.HeaderRelease, rel)
		return
	}
	if tc.Profile.Headers["lean/lean.h"] != liblean.HeaderSHA256 {
		res.NativeExecuted = false
		res.NativeReason = fmt.Sprintf("lean.h digest mismatch for %s on %s", rel, res.Platform)
		return
	}
	if repoRoot == "" {
		res.NativeExecuted = false
		res.NativeReason = "golean repository root with liblean/surface.json not found"
		return
	}

	surface, err := readNativeSurface(filepath.Join(repoRoot, "liblean", "surface.json"))
	if err != nil {
		res.NativeExecuted = true
		res.NativePassed = false
		res.NativeReason = fmt.Sprintf("read liblean/surface.json: %v", err)
		return
	}

	rootTests := []string{"TestVersion", "TestPlatformTarget", "TestCheckVersion", "TestScalars"}
	libTests := []string{"TestSymbols", "TestInline"}
	for _, name := range surface.Inline.Tested {
		libTests = append(libTests, "TestInline/"+name)
	}
	pattern := "^(" + strings.Join(slices.Concat(rootTests, []string{"TestSymbols", "TestInline"}), "|") + ")$"

	cmd := exec.CommandContext(ctx, "go", "test", "-mod=readonly", "-count=1", "-json", "-run", pattern, ".", "./liblean")
	cmd.Dir = repoRoot
	cmd.Env = append(tc.Command(ctx, "lean").Env,
		"GOWORK=off",
		"CGO_ENABLED=0",
		"GOLEAN_UNAVAILABLE="+strings.Join(tc.Profile.Unavailable, ","),
	)
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, runErr := cmd.Output()

	res.NativeExecuted = true
	checkErr := checkNativeTests(bytes.NewReader(out), io.Discard, map[string][]string{
		modulePath:              rootTests,
		modulePath + "/liblean": libTests,
	})
	if runErr != nil {
		res.NativePassed = false
		res.NativeReason = fmt.Sprintf("native tests failed: %v (%s)", runErr, strings.TrimSpace(stderr.String()))
		return
	}
	if checkErr != nil {
		res.NativePassed = false
		res.NativeReason = checkErr.Error()
		return
	}
	res.NativePassed = true
	res.NativeReason = fmt.Sprintf("executed %d root tests and %d inline/symbol checks natively", len(rootTests), len(libTests))
}

func writeQualifyText(w io.Writer, r qualifyReport) {
	fmt.Fprintf(w, "qualify platform=%s bindings=%s passed=%t duration=%dms\n", r.Platform, r.Bindings, r.Passed, r.DurationMs)
	for _, rel := range r.Releases {
		fmt.Fprintf(w, "  %s rev=%s subprocess=%t native_executed=%t native_passed=%t duration=%dms",
			rel.Release, rel.Revision, rel.SubprocessPassed, rel.NativeExecuted, rel.NativePassed, rel.DurationMs)
		if rel.NativeReason != "" {
			fmt.Fprintf(w, " (%s)", rel.NativeReason)
		}
		fmt.Fprintln(w)
		if rel.SubprocessError != "" {
			fmt.Fprintf(w, "    subprocess_error: %s\n", rel.SubprocessError)
		}
		for _, dc := range rel.DifferentialChecks {
			status := "fail"
			if dc.Skipped {
				status = "skip"
			} else if dc.Passed {
				status = "pass"
			}
			fmt.Fprintf(w, "    [%s] %s (%dms): %s\n", status, dc.Name, dc.DurationMs, dc.Detail)
		}
	}
}
