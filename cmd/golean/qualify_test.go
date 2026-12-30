package main

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/tmc/golean/liblean"
)

func TestParseQualifyReleases(t *testing.T) {
	got, err := parseQualifyReleases(" v4.29.1 , v4.34.0, v4.29.1, v4.37.1 ")
	if err != nil {
		t.Fatal(err)
	}
	want := []string{"v4.29.1", "v4.34.0", "v4.37.1"}
	if !slices.Equal(got, want) {
		t.Fatalf("parseQualifyReleases = %v, want %v", got, want)
	}

	for _, bad := range []string{"", " , ", "nightly", "4.37.1", "v4.37.1,bad"} {
		if _, err := parseQualifyReleases(bad); err == nil {
			t.Errorf("parseQualifyReleases(%q) unexpectedly succeeded", bad)
		}
	}
}

func TestRunQualifyFlags(t *testing.T) {
	var stdout, stderr bytes.Buffer
	if err := runQualify([]string{"-unknown-flag"}, &stdout, &stderr); err == nil {
		t.Fatal("accepted unknown flag")
	}
	stdout.Reset()
	stderr.Reset()
	if err := runQualify([]string{"extra-arg"}, &stdout, &stderr); err == nil {
		t.Fatal("accepted positional argument")
	}
	stdout.Reset()
	stderr.Reset()
	if err := runQualify([]string{"-releases", "nightly"}, &stdout, &stderr); err == nil {
		t.Fatal("accepted invalid release")
	}
}

func TestQualifyReportJSON(t *testing.T) {
	rep := qualifyReport{
		Platform:   "darwin-arm64",
		GOOS:       "darwin",
		GOARCH:     "arm64",
		Bindings:   liblean.HeaderRelease,
		NativeFlag: true,
		Passed:     true,
		DurationMs: 42,
		Releases: []qualifyRelease{
			{
				Release:          "v4.34.0",
				Platform:         "darwin-arm64",
				Revision:         "293d5d0c0c3f3dded4688b3ccd6a33939ac5102b",
				SubprocessPassed: true,
				NativeExecuted:   false,
				NativeReason:     "no native profile for v4.34.0",
				DifferentialChecks: []differentialCheck{
					{Name: "environment_oracle", Passed: true, DurationMs: 10},
				},
				DurationMs: 20,
			},
		},
	}
	data, err := json.Marshal(rep)
	if err != nil {
		t.Fatal(err)
	}
	var decoded map[string]any
	if err := json.Unmarshal(data, &decoded); err != nil {
		t.Fatal(err)
	}
	for _, key := range []string{"platform", "bindings", "passed", "releases", "duration_ms"} {
		if _, ok := decoded[key]; !ok {
			t.Errorf("JSON missing top-level key %q", key)
		}
	}
	rels := decoded["releases"].([]any)
	first := rels[0].(map[string]any)
	for _, key := range []string{"release", "platform", "revision", "subprocess_passed", "native_executed", "differential_checks", "duration_ms"} {
		if _, ok := first[key]; !ok {
			t.Errorf("JSON release missing key %q", key)
		}
	}
	if first["native_executed"] != false {
		t.Fatalf("native_executed = %v, want false", first["native_executed"])
	}
}

func TestRunNativeQualificationHonesty(t *testing.T) {
	// Even with -native requested, subprocess-only releases and releases that
	// do not match liblean.HeaderRelease must never report native_executed=true.
	t.Setenv("ELAN_HOME", t.TempDir())
	for _, rel := range []string{"v4.34.0", "v4.29.1"} {
		res := qualifyRelease{
			Release:  rel,
			Platform: runtime.GOOS + "-" + runtime.GOARCH,
		}
		runNativeQualification(t.Context(), rel, ".", &res)
		if res.NativeExecuted {
			t.Fatalf("%s reported NativeExecuted=true without an installed matching runtime", rel)
		}
		if res.NativeReason == "" {
			t.Fatalf("%s missing NativeReason when NativeExecuted=false", rel)
		}
	}
}

func elanHome() string {
	if h := os.Getenv("ELAN_HOME"); h != "" {
		return h
	}
	home, err := os.UserHomeDir()
	if err != nil {
		return ""
	}
	return filepath.Join(home, ".elan")
}

func installedReleases(candidates ...string) []string {
	base := filepath.Join(elanHome(), "toolchains")
	var out []string
	for _, rel := range candidates {
		leanBin := filepath.Join(base, "leanprover--lean4---"+rel, "bin", "lean")
		if _, err := os.Stat(leanBin); err == nil {
			out = append(out, rel)
		}
	}
	return out
}

func TestRunQualifyLive(t *testing.T) {
	if testing.Short() {
		t.Skip("short: runs Lake and Lean qualification checks")
	}
	rels := installedReleases("v4.29.1", "v4.34.0", "v4.36.0", "v4.37.1")
	if len(rels) == 0 {
		t.Skip("no Lean toolchains installed under ELAN_HOME")
	}
	repoRoot, err := findQualifyRepoRoot(".")
	if err != nil {
		t.Fatal(err)
	}

	nativePlatform := (runtime.GOOS == "darwin" && runtime.GOARCH == "arm64") ||
		(runtime.GOOS == "linux" && (runtime.GOARCH == "arm64" || runtime.GOARCH == "amd64"))
	args := []string{"-releases", strings.Join(rels, ","), "-json", "-dir", repoRoot}
	if nativePlatform && slices.Contains(rels, liblean.HeaderRelease) {
		args = append(args, "-native")
	}

	var stdout, stderr bytes.Buffer
	if err := runQualify(args, &stdout, &stderr); err != nil {
		t.Fatalf("runQualify(%v): %v\nstdout:\n%s\nstderr:\n%s", args, err, stdout.String(), stderr.String())
	}

	var rep qualifyReport
	if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
		t.Fatalf("decode JSON report: %v\n%s", err, stdout.String())
	}
	if !rep.Passed || len(rep.Releases) != len(rels) {
		t.Fatalf("unexpected report: %+v", rep)
	}
	for _, rel := range rep.Releases {
		if !rel.SubprocessPassed {
			t.Errorf("%s SubprocessPassed=false: %s", rel.Release, rel.SubprocessError)
		}
		if len(rel.DifferentialChecks) == 0 {
			t.Errorf("%s had no differential checks", rel.Release)
		}
		for _, dc := range rel.DifferentialChecks {
			if !dc.Skipped && !dc.Passed {
				t.Errorf("%s check %s failed: %s", rel.Release, dc.Name, dc.Detail)
			}
		}
		if rel.Release == liblean.HeaderRelease && rep.NativeFlag && nativePlatform {
			if !rel.NativeExecuted || !rel.NativePassed {
				t.Errorf("%s native = (executed=%t, passed=%t, reason=%q)", rel.Release, rel.NativeExecuted, rel.NativePassed, rel.NativeReason)
			}
		} else if rel.NativeExecuted {
			t.Errorf("%s unexpectedly reported NativeExecuted=true", rel.Release)
		}
	}
}
