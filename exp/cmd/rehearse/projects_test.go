package main

import (
	"bytes"
	"context"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/tmc/golean/exp/internal/rehearse"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

func writeConfig(t *testing.T, dir, config string) string {
	t.Helper()
	path := filepath.Join(dir, "projects.json")
	if err := os.WriteFile(path, []byte(config), 0600); err != nil {
		t.Fatal(err)
	}
	return path
}

func TestProjectsLive(t *testing.T) {
	if os.Getenv("GOLEAN_TEST_REHEARSE") != "1" {
		t.Skip("set GOLEAN_TEST_REHEARSE=1 for live project rehearsal")
	}
	repo := repoRootForTest(t)
	libgen := os.Getenv("GOLEAN_TEST_LIBGEN")
	if libgen == "" {
		t.Fatal("set GOLEAN_TEST_LIBGEN to a trusted libgen checkout")
	}
	dir := t.TempDir()
	hello := filepath.Join(dir, "hello")
	if err := rehearse.CopySampleTree(filepath.Join(repo, "examples", "hello"), hello, "", "v4.36.0"); err != nil {
		t.Fatal(err)
	}
	cfg := writeConfig(t, dir, `{"projects":[{"name":"missing","path":"missing","modules":["Missing"]},{"name":"demo","path":"hello","modules":["Hello"]}]}`)
	var out, stderr bytes.Buffer
	code := run(context.Background(), []string{"-repo", repo, "-projects", cfg, "-trust-sample", "-libgen", libgen, "-to", "v4.37.1", "-json"}, &out, &stderr)
	var m matrix
	if err := json.Unmarshal(out.Bytes(), &m); err != nil || code != 2 || !reflect.DeepEqual(m.Affected, []string{"missing"}) || len(m.Projects) != 2 {
		t.Fatalf("exit %d (%v): %s\n%.1800s", code, err, &stderr, &out)
	}
	project := m.Projects[1]
	if project.PinPatch == "" {
		t.Fatalf("missing patch: %+v", project)
	}
	cmd := exec.Command("git", "apply", "--check", "-")
	cmd.Stdin = strings.NewReader(project.PinPatch)
	cmd.Dir = hello
	if data, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("patch does not apply: %v: %s", err, data)
	}
	pin, err := os.ReadFile(filepath.Join(hello, "lean-toolchain"))
	if err != nil || string(pin) != "leanprover/lean4:v4.36.0\n" {
		t.Fatalf("pin changed: %q, %v", pin, err)
	}
	if _, err := os.Stat(filepath.Join(hello, ".lake")); !os.IsNotExist(err) {
		t.Fatalf("source built in place: %v", err)
	}
}

func TestProjectValidation(t *testing.T) {
	const valid = `{"name":"demo","path":"demo","modules":["Demo"]}`
	for _, tt := range []struct {
		name, config string
		args         []string
	}{
		{"trust", valid, nil},
		{"flags", valid, []string{"-trust-sample", "-from", "v4.34.0"}},
		{"empty", "", []string{"-trust-sample"}},
		{"duplicate", valid + "," + valid, []string{"-trust-sample"}},
		{"unknown", `{"name":"demo","path":"demo","modules":["Demo"],"trust":true}`, []string{"-trust-sample"}},
		{"missing modules", `{"name":"demo","path":"demo"}`, []string{"-trust-sample"}},
		{"option", `{"name":"demo","path":"demo","modules":["--help"]}`, []string{"-trust-sample"}},
	} {
		t.Run(tt.name, func(t *testing.T) {
			cfg := writeConfig(t, t.TempDir(), `{"projects":[`+tt.config+`]}`)
			var out, stderr bytes.Buffer
			args := append([]string{"-projects", cfg, "-to", "v4.37.1"}, tt.args...)
			code := runWith(context.Background(), args, &out, &stderr, func(context.Context, rehearse.Options) (*rehearse.Report, error) {
				t.Fatal("unexpected project execution")
				return nil, nil
			})
			if code != 2 || stderr.Len() == 0 || out.Len() != 0 {
				t.Fatalf("exit %d stdout %q stderr %q", code, &out, &stderr)
			}
		})
	}
}

func successfulReport(o rehearse.Options) *rehearse.Report {
	side := &rehearse.SampleSideResult{BuildPassed: true, Leanvet: &rehearse.LeanvetSideSummary{Complete: true}, BuildSHA256ByMod: map[string]string{"Demo": "digest"}}
	return &rehearse.Report{
		From: o.From, To: o.To, Verdict: rehearse.VerdictPassed,
		Native:   &rehearse.NativeComparison{To: &rehearse.NativeTestResult{Status: rehearse.StatusPassed}},
		Sample:   &rehearse.SampleComparison{Trusted: true, From: side, To: side},
		DeclDiff: &rehearse.DeclDiffComparison{Status: rehearse.StatusPassed},
	}
}

func TestProjectEvidence(t *testing.T) {
	for _, tt := range []struct {
		name  string
		code  int
		patch bool
		flags []string
	}{
		{"pass", 0, true, nil},
		{"skip native", 0, false, []string{"-skip-native"}},
		{"missing digest", 2, false, nil},
		{"missing audit", 1, false, []string{"-strict"}},
		{"missing native", 2, false, nil},
		{"missing diff", 2, false, nil},
		{"stale pin", 2, false, nil},
		{"mismatch", 2, false, nil},
		{"failure", 1, false, nil},
	} {
		t.Run(tt.name, func(t *testing.T) {
			dir := t.TempDir()
			pin := filepath.Join(dir, "lean-toolchain")
			writePin := func(release string) {
				t.Helper()
				if err := os.WriteFile(pin, []byte("leanprover/lean4:"+release+"\n"), 0600); err != nil {
					t.Fatal(err)
				}
			}
			writePin("v4.34.0")
			if tt.name == "mismatch" {
				writePin("v4.36.0")
			}
			cfg := writeConfig(t, dir, `{"projects":[{"name":"demo","path":".","from":"v4.34.0","modules":["Demo"]}]}`)
			var out, stderr bytes.Buffer
			var snapshot string
			args := append([]string{"-projects", cfg, "-trust-sample", "-to", "v4.37.1", "-json"}, tt.flags...)
			code := runWith(context.Background(), args, &out, &stderr, func(_ context.Context, o rehearse.Options) (*rehearse.Report, error) {
				if tt.name == "mismatch" || o.From != "v4.34.0" || o.SampleDir == dir || !o.TrustSample {
					t.Fatalf("unexpected execution %+v", o)
				}
				snapshot = o.SampleDir
				r := successfulReport(o)
				switch tt.name {
				case "missing digest":
					r.Sample.To.BuildSHA256ByMod = nil
				case "missing audit":
					r.Sample.From.Leanvet = nil
				case "missing native":
					r.Native = nil
				case "missing diff":
					r.DeclDiff = nil
				case "stale pin":
					writePin("v4.29.1")
				case "failure":
					r.Verdict = rehearse.VerdictFailed
					r.Summary.Failed = 1
				}
				return r, nil
			})
			var m matrix
			if err := json.Unmarshal(out.Bytes(), &m); err != nil || code != tt.code || m.ExitCode != tt.code || len(m.Projects) != 1 || (m.Projects[0].PinPatch != "") != tt.patch || (len(m.Affected) > 0) != (tt.code != 0) {
				t.Fatalf("exit %d (%v): %s\n%s", code, err, &stderr, &out)
			}
			if _, err := os.Stat(snapshot); !os.IsNotExist(err) {
				t.Errorf("snapshot still present: %v", err)
			}
		})
	}
}

func TestProjectsMixed(t *testing.T) {
	root := t.TempDir()
	for name, release := range map[string]string{"one": "v4.34.0", "two": "v4.36.0"} {
		path := filepath.Join(root, name)
		if err := os.Mkdir(path, 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(path, "lean-toolchain"), []byte("leanprover/lean4:"+release+"\n"), 0600); err != nil {
			t.Fatal(err)
		}
	}
	cfg := writeConfig(t, root, `{"projects":[
		{"name":"one","path":"one","modules":["Demo"]},
		{"name":"two","path":"two","modules":["Demo"]},
		{"name":"missing","path":"missing","modules":["Demo"]}
	]}`)
	var out, stderr bytes.Buffer
	var releases []string
	code := runWith(context.Background(), []string{"-projects", cfg, "-trust-sample", "-to", "v4.37.1"}, &out, &stderr, func(_ context.Context, o rehearse.Options) (*rehearse.Report, error) {
		releases = append(releases, o.From)
		r := successfulReport(o)
		if o.From == "v4.34.0" {
			r.Verdict = rehearse.VerdictFailed
			r.Summary.Failed = 1
		}
		return r, nil
	})
	if code != 1 || !reflect.DeepEqual(releases, []string{"v4.34.0", "v4.36.0"}) {
		t.Fatalf("exit %d releases %v stderr %s", code, releases, &stderr)
	}
	if strings.Count(out.String(), "--- a/lean-toolchain") != 1 || !strings.Contains(out.String(), "-leanprover/lean4:v4.36.0\n+leanprover/lean4:v4.37.1\n") || !strings.Contains(out.String(), "2 affected [one, missing]") {
		t.Fatalf("unexpected matrix:\n%s", &out)
	}
}

func TestNestedProject(t *testing.T) {
	root := t.TempDir()
	files := map[string]string{
		"proof/lean-toolchain":    "leanprover/lean4:v4.36.0\n",
		"testdata/tree-math.json": "[]",
		"proof/lakefile.toml": `name = "demo"
[[lean_lib]]
name = "Demo"
needs = ["vectors"]
[[input_file]]
name = "vectors"
path = "../testdata/tree-math.json"
text = true
`,
		"proof/Demo.lean": `#eval do
  let data ← IO.FS.readFile "../testdata/tree-math.json"
  if data != "[]" then throw (IO.userError "wrong test data")
def ok : Bool := true
`,
	}
	for name, body := range files {
		path := filepath.Join(root, name)
		if err := os.MkdirAll(filepath.Dir(path), 0700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	cfg := writeConfig(t, root, `{"projects":[{"name":"demo","path":".","lakeDir":"proof","modules":["Demo"]}]}`)
	var out, stderr bytes.Buffer
	code := runWith(t.Context(), []string{"-projects", cfg, "-trust-sample", "-to", "v4.37.1", "-json"}, &out, &stderr, func(ctx context.Context, o rehearse.Options) (*rehearse.Report, error) {
		if o.SampleLakeDir != "proof" {
			t.Fatalf("lakeDir = %q", o.SampleLakeDir)
		}
		for _, release := range []string{o.From, o.To} {
			dst := t.TempDir()
			if err := rehearse.CopySampleTree(o.SampleDir, dst, o.SampleLakeDir, release); err != nil {
				t.Fatal(err)
			}
			project := filepath.Join(dst, "proof")
			pin, err := os.ReadFile(filepath.Join(project, "lean-toolchain"))
			if err != nil || string(pin) != "leanprover/lean4:"+release+"\n" {
				t.Fatalf("pin %q: %v", pin, err)
			}
			if _, err := os.Stat(filepath.Join(dst, "lean-toolchain")); !os.IsNotExist(err) {
				t.Fatalf("wrote root pin: %v", err)
			}
			data, err := os.ReadFile(filepath.Join(project, "../testdata/tree-math.json"))
			if err != nil || string(data) != "[]" {
				t.Fatalf("sibling data %q: %v", data, err)
			}
			if os.Getenv("GOLEAN_TEST_REHEARSE") == "1" {
				tc, err := toolchain.Open(ctx, release)
				if err != nil {
					t.Fatal(err)
				}
				if res, err := lake.Build(ctx, tc, project, lake.BuildOptions{}, "Demo"); err != nil {
					t.Fatalf("%s lake build: %v: %+v", release, err, res)
				}
			}
		}
		return successfulReport(o), nil
	})
	var m matrix
	if err := json.Unmarshal(out.Bytes(), &m); err != nil || code != 0 || len(m.Projects) != 1 {
		t.Fatalf("exit %d (%v): %s\n%s", code, err, &stderr, &out)
	}
	patch := m.Projects[0].PinPatch
	if !strings.HasPrefix(patch, "--- a/proof/lean-toolchain\n+++ b/proof/lean-toolchain\n") {
		t.Fatalf("wrong patch path: %s", patch)
	}
	cmd := exec.Command("git", "apply", "--check", "-")
	cmd.Stdin = strings.NewReader(patch)
	cmd.Dir = root
	if data, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("nested patch: %v: %s", err, data)
	}
}

func TestRejectLakeDirTraversal(t *testing.T) {
	root := t.TempDir()
	for _, dir := range []string{"../outside", "proof/../other", "/absolute", "proof/.lake", "proof/.git/worktrees", "proof\\..\\other", "proof\nother", "C:/other"} {
		data, err := json.Marshal(map[string][]project{"projects": {{Name: "fixture", Path: ".", LakeDir: dir, Modules: []string{"Demo"}}}})
		if err != nil {
			t.Fatal(err)
		}
		if _, err := readProjects(writeConfig(t, root, string(data))); err == nil {
			t.Errorf("accepted lakeDir %q", dir)
		}
		if err := rehearse.CopySampleTree(root, t.TempDir(), dir, "v4.37.1"); err == nil {
			t.Errorf("copied unsafe lakeDir %q", dir)
		}
	}
}
