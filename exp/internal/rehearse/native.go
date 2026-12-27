package rehearse

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"

	"github.com/tmc/golean/toolchain"
)

const goleanModulePath = "github.com/tmc/golean"

// RootNativeTests lists the root-package native qualification tests executed in Phase 3.
var RootNativeTests = []string{
	"TestIncHeader",
	"TestVersion",
	"TestPlatformTarget",
	"TestCheckVersion",
	"TestScalars",
	"TestString",
	"TestOwnedArgument",
	"TestConstructor",
	"TestIOResult",
	"TestLayout",
}

// LibleanNativeTests lists the liblean-package qualification tests executed in Phase 3.
var LibleanNativeTests = []string{
	"TestSymbols",
	"TestInline",
	"TestImportDoesNotLoad",
	"TestHasUnknownSymbol",
	"TestCheckLibSymUnknown",
	"TestLoadConflict",
	"TestSymbolErrorCause",
	"TestBindFailuresReportsUnbound",
	"TestLibraryConflictImplicit",
}

// TestGroupCounts tallies expected, passed, failed, and skipped test events.
type TestGroupCounts struct {
	Expected int `json:"expected"`
	Passed   int `json:"passed"`
	Failed   int `json:"failed"`
	Skipped  int `json:"skipped"`
}

// NativeTestResult summarizes scratch native runtime and inline C comparison tests.
type NativeTestResult struct {
	Label           string          `json:"label"`
	Status          Status          `json:"status"`
	Root            TestGroupCounts `json:"root"`
	Liblean         TestGroupCounts `json:"liblean"`
	Inline          TestGroupCounts `json:"inline"`
	MissingRequired []string        `json:"missingRequired,omitempty"`
	FailedTests     []string        `json:"failedTests,omitempty"`
	SkippedTests    []string        `json:"skippedTests,omitempty"`
	Error           string          `json:"error,omitempty"`
}

// NativeComparison holds Phase 3 native test results for -from and -to.
type NativeComparison struct {
	From *NativeTestResult `json:"from,omitempty"`
	To   *NativeTestResult `json:"to,omitempty"`
}

// ParseNativeTestJSON parses a `go test -json` event stream and verifies that
// every required root test, liblean test, and TestInline/<fn> subtest emitted
// an actual "pass" event. Any failure, skip, or missing pass event sets Status
// to [StatusFailed].
func ParseNativeTestJSON(r io.Reader, modulePath string, rootTests, libleanTests, inlineTested []string) (NativeTestResult, error) {
	res := NativeTestResult{
		Root:    TestGroupCounts{Expected: len(rootTests)},
		Liblean: TestGroupCounts{Expected: len(libleanTests)},
		Inline:  TestGroupCounts{Expected: len(inlineTested)},
	}

	type testKey struct{ pkg, name string }
	type bucket int
	const (
		bucketRoot bucket = iota + 1
		bucketLiblean
		bucketInline
	)

	required := make(map[testKey]bucket, len(rootTests)+len(libleanTests)+len(inlineTested))
	for _, name := range rootTests {
		required[testKey{modulePath, name}] = bucketRoot
	}
	libleanPkg := modulePath + "/liblean"
	for _, name := range libleanTests {
		required[testKey{libleanPkg, name}] = bucketLiblean
	}
	for _, fn := range inlineTested {
		required[testKey{libleanPkg, "TestInline/" + fn}] = bucketInline
	}

	outcomes := make(map[testKey]string, len(required))
	var failed, skipped []string

	dec := json.NewDecoder(r)
	for {
		var ev struct {
			Action  string `json:"Action"`
			Package string `json:"Package"`
			Test    string `json:"Test"`
			Output  string `json:"Output"`
		}
		if err := dec.Decode(&ev); err == io.EOF {
			break
		} else if err != nil {
			return res, fmt.Errorf("decode go test -json event: %w", err)
		}
		if ev.Test == "" {
			if ev.Action == "fail" && ev.Package != "" {
				failed = append(failed, ev.Package+" (package)")
			}
			continue
		}
		k := testKey{ev.Package, ev.Test}
		switch ev.Action {
		case "pass", "fail", "skip":
			if _, ok := required[k]; ok {
				outcomes[k] = ev.Action
			}
			if ev.Action == "fail" {
				failed = append(failed, ev.Package+"."+ev.Test)
			} else if ev.Action == "skip" {
				skipped = append(skipped, ev.Package+"."+ev.Test)
			}
		}
	}

	var missing []string
	for k, b := range required {
		act := outcomes[k]
		var grp *TestGroupCounts
		switch b {
		case bucketRoot:
			grp = &res.Root
		case bucketLiblean:
			grp = &res.Liblean
		case bucketInline:
			grp = &res.Inline
		}
		switch act {
		case "pass":
			grp.Passed++
		case "fail":
			grp.Failed++
			missing = append(missing, k.pkg+"."+k.name)
		case "skip":
			grp.Skipped++
			missing = append(missing, k.pkg+"."+k.name)
		default:
			missing = append(missing, k.pkg+"."+k.name)
		}
	}

	res.MissingRequired = sortCompact(missing)
	res.FailedTests = sortCompact(failed)
	res.SkippedTests = sortCompact(skipped)

	if len(res.MissingRequired) > 0 || len(res.FailedTests) > 0 || len(res.SkippedTests) > 0 {
		res.Status = StatusFailed
	} else {
		res.Status = StatusPassed
	}
	return res, nil
}

func runNativePhase(
	ctx context.Context,
	repoRoot, tmpDir string,
	opts Options,
	prof *ProfileComparison,
	fromTC, toTC *toolchain.Toolchain,
	surf *SurfaceComparison,
	art *surfaceArtifacts,
) (PhaseReport, *NativeComparison, []string, []string) {
	phase := PhaseReport{
		ID:   "native_runtime",
		Name: "Native Runtime & C Comparison Counts",
	}
	comp := &NativeComparison{}
	var skips, limitations []string

	if opts.SkipNative {
		msg := "native runtime & C comparison tests skipped via -skip-native"
		skips = append(skips, msg)
		phase.Checks = append(phase.Checks, Check{
			Name:    "native_tests",
			Status:  StatusSkipped,
			Summary: msg,
		})
		phase.Status = StatusSkipped
		phase.Summary = msg
		return phase, comp, skips, limitations
	}
	if art == nil || !art.libgenReady {
		phase.Checks = append(phase.Checks, Check{
			Name:    "native_tests",
			Status:  StatusMissingPrerequisite,
			Summary: "native runtime tests require a valid -libgen checkout and host clang",
		})
		phase.Status = StatusMissingPrerequisite
		phase.Summary = "skipped due to missing libgen/clang prerequisite"
		return phase, comp, skips, limitations
	}

	fromRes, fromCheck, fromSkip := runNativeSide(ctx, repoRoot, tmpDir, "from", prof.From, fromTC, art.fromDir, art.fromSurface)
	comp.From = &fromRes
	phase.Checks = append(phase.Checks, fromCheck)
	if fromSkip != "" {
		skips = append(skips, fromSkip)
	}

	toRes, toCheck, toSkip := runNativeSide(ctx, repoRoot, tmpDir, "to", prof.To, toTC, art.toDir, art.toSurface)
	comp.To = &toRes
	phase.Checks = append(phase.Checks, toCheck)
	if toSkip != "" {
		skips = append(skips, toSkip)
	}

	if fromRes.Status == StatusPassed && toRes.Status == StatusPassed && fromRes.Inline.Passed != toRes.Inline.Passed {
		phase.Notes = append(phase.Notes, fmt.Sprintf("inline C comparison count changed: %d -> %d", fromRes.Inline.Passed, toRes.Inline.Passed))
	}

	phase.Status = RollupStatus(phase.Checks)
	phase.Summary = fmt.Sprintf("from=%s (root=%d/%d liblean=%d/%d inline=%d/%d), to=%s (root=%d/%d liblean=%d/%d inline=%d/%d)",
		fromRes.Label, fromRes.Root.Passed, fromRes.Root.Expected, fromRes.Liblean.Passed, fromRes.Liblean.Expected, fromRes.Inline.Passed, fromRes.Inline.Expected,
		toRes.Label, toRes.Root.Passed, toRes.Root.Expected, toRes.Liblean.Passed, toRes.Liblean.Expected, toRes.Inline.Passed, toRes.Inline.Expected)
	return phase, comp, skips, limitations
}

func runNativeSide(
	ctx context.Context,
	repoRoot, tmpDir, role string,
	side ToolchainSide,
	tc *toolchain.Toolchain,
	genDir string,
	surf *Surface,
) (NativeTestResult, Check, string) {
	checkName := role + "_native_tests"
	res := NativeTestResult{Label: side.Label}

	if !side.Installed || tc == nil {
		res.Status = StatusMissingPrerequisite
		return res, Check{
			Name:    checkName,
			Status:  StatusMissingPrerequisite,
			Summary: fmt.Sprintf("native tests for %s skipped: toolchain %s unavailable", role, side.Label),
		}, ""
	}
	if !side.NativeCapable {
		res.Status = StatusSkipped
		msg := fmt.Sprintf("native tests skipped for %s (%s is subprocess-only)", role, side.Label)
		return res, Check{
			Name:    checkName,
			Status:  StatusSkipped,
			Summary: msg,
		}, msg
	}
	if surf == nil || genDir == "" {
		res.Status = StatusSkipped
		msg := fmt.Sprintf("native tests skipped for %s (%s bindings did not regenerate)", role, side.Label)
		return res, Check{
			Name:    checkName,
			Status:  StatusSkipped,
			Summary: msg,
		}, msg
	}

	workDir := filepath.Join(tmpDir, "native-"+role)
	if err := stageNativeScratchDir(repoRoot, genDir, workDir); err != nil {
		res.Status = StatusFailed
		res.Error = err.Error()
		return res, Check{
			Name:    checkName,
			Status:  StatusFailed,
			Summary: fmt.Sprintf("stage native scratch dir for %s: %v", side.Label, err),
		}, ""
	}

	pattern := "^(" + strings.Join(slices.Concat(RootNativeTests, LibleanNativeTests), "|") + ")$"
	cmd := exec.CommandContext(ctx, "go", "test", "-mod=readonly", "-count=1", "-json", "-run", pattern, ".", "./liblean")
	cmd.Dir = workDir
	cmd.Env = append(tc.Command(ctx, "lean").Env,
		"GOWORK=off",
		"CGO_ENABLED=0",
		"GOLEAN_UNAVAILABLE="+strings.Join(tc.Profile.Unavailable, ","),
	)
	var stderrBuf bytes.Buffer
	cmd.Stderr = &stderrBuf
	out, runErr := cmd.Output()

	parsed, parseErr := ParseNativeTestJSON(bytes.NewReader(out), goleanModulePath, RootNativeTests, LibleanNativeTests, surf.Inline.Tested)
	parsed.Label = side.Label
	if parseErr != nil {
		parsed.Status = StatusFailed
		parsed.Error = fmt.Sprintf("parse go test -json output: %v", parseErr)
		if stderrStr := compactOutput(stderrBuf.Bytes()); stderrStr != "" {
			parsed.Error += ": " + stderrStr
		}
		return parsed, Check{
			Name:    checkName,
			Status:  StatusFailed,
			Summary: fmt.Sprintf("%s native test output parse failed: %v", side.Label, parseErr),
			Details: splitCompactLines(stderrBuf.Bytes()),
		}, ""
	}
	if runErr != nil && parsed.Status != StatusFailed {
		parsed.Status = StatusFailed
		parsed.Error = runErr.Error()
		if stderrStr := compactOutput(stderrBuf.Bytes()); stderrStr != "" {
			parsed.Error += ": " + stderrStr
		}
	}

	var details []string
	if len(parsed.FailedTests) > 0 {
		details = append(details, "failed: "+strings.Join(parsed.FailedTests, ", "))
	}
	if len(parsed.SkippedTests) > 0 {
		details = append(details, "skipped: "+strings.Join(parsed.SkippedTests, ", "))
	}
	if len(parsed.MissingRequired) > 0 {
		n := min(len(parsed.MissingRequired), 10)
		details = append(details, fmt.Sprintf("missing required passes (%d): %s", len(parsed.MissingRequired), strings.Join(parsed.MissingRequired[:n], ", ")))
	}
	if parsed.Error != "" {
		details = append(details, parsed.Error)
	}

	summary := fmt.Sprintf("%s native tests: root %d/%d, liblean %d/%d, inline %d/%d passed",
		side.Label,
		parsed.Root.Passed, parsed.Root.Expected,
		parsed.Liblean.Passed, parsed.Liblean.Expected,
		parsed.Inline.Passed, parsed.Inline.Expected)
	if parsed.Status == StatusFailed {
		summary += fmt.Sprintf(" (failed=%d skipped=%d missing=%d)", len(parsed.FailedTests), len(parsed.SkippedTests), len(parsed.MissingRequired))
	}

	return parsed, Check{
		Name:    checkName,
		Status:  parsed.Status,
		Summary: summary,
		Details: details,
	}, ""
}

func stageNativeScratchDir(repoRoot, genDir, dstDir string) error {
	if err := os.MkdirAll(dstDir, 0700); err != nil {
		return err
	}
	src := os.DirFS(repoRoot)
	for _, entry := range []string{"go.mod", "go.sum", "testdata", "liblean"} {
		if _, err := fs.Stat(src, entry); err != nil {
			return fmt.Errorf("repo root missing %s: %w", entry, err)
		}
	}
	err := fs.WalkDir(src, ".", func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			if path == "." {
				return nil
			}
			if path != "testdata" && path != "liblean" {
				return fs.SkipDir
			}
			return os.MkdirAll(filepath.Join(dstDir, path), 0700)
		}
		if !d.Type().IsRegular() {
			return nil
		}
		if strings.HasPrefix(path, "liblean/") && path != "liblean/inline_test.go" && path != "liblean/symbols_test.go" {
			return nil
		}
		if !strings.Contains(path, "/") && !strings.HasSuffix(path, ".go") && path != "go.mod" && path != "go.sum" {
			return nil
		}
		data, err := fs.ReadFile(src, path)
		if err != nil {
			return err
		}
		return os.WriteFile(filepath.Join(dstDir, path), data, 0600)
	})
	if err != nil {
		return err
	}

	// Copy freshly generated bindings from genDir into dstDir/liblean.
	entries, err := os.ReadDir(genDir)
	if err != nil {
		return fmt.Errorf("read generated bindings %s: %w", genDir, err)
	}
	for _, e := range entries {
		if e.IsDir() || !e.Type().IsRegular() {
			continue
		}
		data, err := os.ReadFile(filepath.Join(genDir, e.Name()))
		if err != nil {
			return err
		}
		if err := os.WriteFile(filepath.Join(dstDir, "liblean", e.Name()), data, 0600); err != nil {
			return err
		}
	}
	return nil
}
