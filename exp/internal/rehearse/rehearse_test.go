package rehearse

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"io/fs"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/environment"
	"github.com/tmc/golean/exp/internal/leandiff"
	"github.com/tmc/golean/exp/internal/vet"
	"github.com/tmc/golean/toolchain"
)

func repoRootForTest(t *testing.T) string {
	t.Helper()
	wd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	dir := wd
	for {
		if _, err := os.Stat(filepath.Join(dir, "go.mod")); err == nil {
			if _, err := os.Stat(filepath.Join(dir, "liblean", "surface.json")); err == nil {
				return dir
			}
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			t.Fatalf("could not locate golean repo root from %s", wd)
		}
		dir = parent
	}
}

func TestIsExactRelease(t *testing.T) {
	tests := []struct {
		label string
		want  bool
	}{
		{"v4.36.0", true},
		{"v4.37.1", true},
		{"v4.38.0-rc1", true},
		{"v4.29.1", true},
		{"v4.36", false},
		{"4.36.0", false},
		{"v5.0.0", false},
		{"nightly-2026-01-01", false},
		{"v4.36.0-beta1", false},
		{"v4.36.0;rm -rf /", false},
		{"", false},
	}
	for _, tc := range tests {
		if got := IsExactRelease(tc.label); got != tc.want {
			t.Errorf("IsExactRelease(%q) = %t, want %t", tc.label, got, tc.want)
		}
	}
}

func TestLoadCandidateProfile(t *testing.T) {
	dir := t.TempDir()

	valid := filepath.Join(dir, "valid.json")
	if err := os.WriteFile(valid, []byte(`{
		"release": "v4.38.0",
		"revision": "abcdef123456",
		"lake": "Lake version 5.0.0",
		"platform": "darwin-arm64",
		"headers": {"lean.h": "aaaa"}
	}`), 0o600); err != nil {
		t.Fatal(err)
	}
	got, err := LoadCandidateProfile(valid)
	if err != nil {
		t.Fatalf("LoadCandidateProfile(valid) error: %v", err)
	}
	if got.Release != "v4.38.0" || got.Revision != "abcdef123456" || got.Headers["lean.h"] != "aaaa" {
		t.Fatalf("unexpected profile: %+v", got)
	}

	badCases := []struct {
		name string
		body string
	}{
		{"unknown_field", `{"release":"v4.38.0","bogus":true}`},
		{"trailing_data", `{"release":"v4.38.0"}{"extra":1}`},
		{"invalid_release", `{"release":"nightly-2026"}`},
		{"malformed_json", `{not json`},
	}
	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			p := filepath.Join(dir, tc.name+".json")
			if err := os.WriteFile(p, []byte(tc.body), 0o600); err != nil {
				t.Fatal(err)
			}
			if _, err := LoadCandidateProfile(p); err == nil {
				t.Fatalf("LoadCandidateProfile(%s) succeeded, want error", tc.name)
			}
		})
	}

	if _, err := LoadCandidateProfile(filepath.Join(dir, "does-not-exist.json")); err == nil {
		t.Fatalf("LoadCandidateProfile(missing) succeeded, want error")
	}
}

func TestDiffProfiles(t *testing.T) {
	base := toolchain.Profile{
		Release:     "v4.36.0",
		Revision:    "rev-a",
		Lake:        "Lake 5.0.0-a",
		Platform:    "darwin-arm64",
		Counter:     "",
		Headers:     map[string]string{"config.h": "h1", "lean.h": "h2"},
		Retire:      []string{"lean_old"},
		Unavailable: []string{"lean_unavail_a"},
	}

	same := DiffProfiles(base, base)
	if same.HasAnyChange() {
		t.Fatalf("identical profiles reported changes: %+v", same)
	}
	if same.FromCounter != "sticky" || same.ToCounter != "sticky" {
		t.Fatalf("counter normalization failed: from=%q to=%q", same.FromCounter, same.ToCounter)
	}
	if len(same.HeaderDiffs) != 2 || same.HeaderDiffs[0].Header != "config.h" || same.HeaderDiffs[1].Header != "lean.h" {
		t.Fatalf("unexpected header order: %+v", same.HeaderDiffs)
	}

	next := toolchain.Profile{
		Release:     "v4.37.1",
		Revision:    "rev-b",
		Lake:        "Lake 5.0.0-b",
		Platform:    "linux-amd64",
		Counter:     "legacy",
		Headers:     map[string]string{"config.h": "h1", "lean.h": "h2-changed", "new.h": "h3"},
		Retire:      []string{"lean_string_data"},
		Unavailable: []string{"lean_unavail_b"},
	}
	diff := DiffProfiles(base, next)
	if !diff.HasAnyChange() {
		t.Fatalf("expected HasAnyChange=true")
	}
	if !diff.ReleaseChanged || !diff.RevisionChanged || !diff.LakeChanged || !diff.PlatformChanged || !diff.CounterChanged {
		t.Fatalf("expected all metadata flags changed: %+v", diff)
	}
	if diff.FromCounter != "sticky" || diff.ToCounter != "legacy" {
		t.Fatalf("unexpected counters: %s -> %s", diff.FromCounter, diff.ToCounter)
	}
	if !slices.Equal(diff.RetireAdded, []string{"lean_string_data"}) || !slices.Equal(diff.RetireRemoved, []string{"lean_old"}) {
		t.Fatalf("unexpected retire diff: +%v -%v", diff.RetireAdded, diff.RetireRemoved)
	}
	if !slices.Equal(diff.UnavailableAdded, []string{"lean_unavail_b"}) || !slices.Equal(diff.UnavailableRemoved, []string{"lean_unavail_a"}) {
		t.Fatalf("unexpected unavailable diff: +%v -%v", diff.UnavailableAdded, diff.UnavailableRemoved)
	}
	wantHeaders := map[string]bool{"config.h": false, "lean.h": true, "new.h": true}
	if len(diff.HeaderDiffs) != len(wantHeaders) {
		t.Fatalf("got %d header diffs, want %d", len(diff.HeaderDiffs), len(wantHeaders))
	}
	for _, h := range diff.HeaderDiffs {
		if h.Changed != wantHeaders[h.Header] {
			t.Errorf("header %s changed=%t, want %t", h.Header, h.Changed, wantHeaders[h.Header])
		}
	}
}

func TestDiscoverLocalCandidates(t *testing.T) {
	elanHome := t.TempDir()
	repoDir := t.TempDir()

	releasesDir := filepath.Join(repoDir, "toolchain", "releases")
	if err := os.MkdirAll(releasesDir, 0o700); err != nil {
		t.Fatal(err)
	}
	nativeFile := embeddedProfileFilename("v4.37.1", runtime.GOOS, runtime.GOARCH)
	if err := os.WriteFile(filepath.Join(releasesDir, nativeFile), []byte(`{}`), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(releasesDir, "v4.34.0-subprocess.json"), []byte(`{}`), 0o600); err != nil {
		t.Fatal(err)
	}

	tcRoot := filepath.Join(elanHome, "toolchains")
	for _, dirName := range []string{
		"leanprover--lean4---v4.37.1",
		"leanprover--lean4---v4.34.0",
		"leanprover--lean4---v4.34.1",
		"leanprover--lean4---v4.38.0-rc1",
		"leanprover--lean4---nightly-2026-01-01",
		"other-toolchain",
	} {
		if err := os.MkdirAll(filepath.Join(tcRoot, dirName), 0o700); err != nil {
			t.Fatal(err)
		}
	}
	// Non-directory entry should be ignored.
	if err := os.WriteFile(filepath.Join(tcRoot, "leanprover--lean4---v4.39.0"), []byte("file"), 0o600); err != nil {
		t.Fatal(err)
	}

	got := DiscoverLocalCandidates(elanHome, repoDir)
	want := []string{"v4.34.1", "v4.38.0-rc1"}
	if !slices.Equal(got, want) {
		t.Fatalf("DiscoverLocalCandidates = %v, want %v", got, want)
	}
}

func TestParseAndDiffSurfaces(t *testing.T) {
	if _, err := ParseSurface([]byte(`{}`)); err == nil {
		t.Fatal("ParseSurface(empty) succeeded, want error")
	}
	if _, err := ParseSurface([]byte(`{"c_declarations":[{"Name":"f","ReturnType":"void"}]}`)); err == nil {
		t.Fatal("ParseSurface(no inline tested) succeeded, want error")
	}

	fromJSON := `{
		"release": "v4.36.0",
		"revision": "rev1",
		"headers_sha256": {"lean.h": "aaa"},
		"bound": ["lean_foo", "lean_string_data", "lean_nat_shiftl"],
		"skipped": {"lean_varargs": "variadic"},
		"c_declarations": [
			{"Name": "lean_foo", "ReturnType": "void", "Params": [{"Type": "int"}]},
			{"Name": "lean_string_data", "ReturnType": "const char *", "Params": [{"Type": "lean_obj_arg"}]},
			{"Name": "lean_nat_shiftl", "ReturnType": "lean_obj_res", "Params": [{"Type": "b_lean_obj_arg"}]},
			{"Name": "lean_varargs", "ReturnType": "void", "Params": []}
		],
		"inline": {
			"translated": ["lean_box", "lean_retired_inline", "lean_lost_inline"],
			"tested": ["lean_box", "lean_retired_inline", "lean_lost_inline"],
			"skipped": {"lean_inline_skip": "unsupported"}
		}
	}`
	toJSON := `{
		"release": "v4.37.1",
		"revision": "rev2",
		"headers_sha256": {"lean.h": "bbb"},
		"bound": ["lean_foo", "lean_bar"],
		"skipped": {},
		"c_declarations": [
			{"Name": "lean_foo", "ReturnType": "void", "Params": [{"Type": "int"}]},
			{"Name": "lean_bar", "ReturnType": "size_t", "Params": []}
		],
		"inline": {
			"translated": ["lean_box", "lean_nat_shiftl", "lean_nat_hash"],
			"tested": ["lean_box", "lean_nat_hash"],
			"skipped": {"lean_uint64_mul_mod": "unsigned __int128"}
		}
	}`

	fromSurf, err := ParseSurface([]byte(fromJSON))
	if err != nil {
		t.Fatalf("ParseSurface(from): %v", err)
	}
	toSurf, err := ParseSurface([]byte(toJSON))
	if err != nil {
		t.Fatalf("ParseSurface(to): %v", err)
	}

	if same := DiffSurfaces(fromSurf, fromSurf, nil); same.HasChanges() {
		t.Fatalf("identical surface diff reported changes: %+v", same)
	}

	// Case 1: lean_lost_inline is NOT retired -> appears in InlineLostUnretired.
	diffUnretired := DiffSurfaces(fromSurf, toSurf, []string{"lean_string_data", "lean_retired_inline"})
	if !diffUnretired.HasChanges() {
		t.Fatalf("expected HasChanges=true")
	}
	if diffUnretired.FromCounts.Bound != 3 || diffUnretired.ToCounts.Bound != 2 {
		t.Fatalf("unexpected bound counts: %d -> %d", diffUnretired.FromCounts.Bound, diffUnretired.ToCounts.Bound)
	}
	if diffUnretired.FromCounts.InlineTranslated != 3 || diffUnretired.FromCounts.InlineTotal != 4 || diffUnretired.FromCounts.InlineTested != 3 {
		t.Fatalf("unexpected from inline counts: %+v", diffUnretired.FromCounts)
	}
	if diffUnretired.ToCounts.InlineTranslated != 3 || diffUnretired.ToCounts.InlineTotal != 4 || diffUnretired.ToCounts.InlineTested != 2 {
		t.Fatalf("unexpected to inline counts: %+v", diffUnretired.ToCounts)
	}
	if !slices.Equal(diffUnretired.RetiredRemoved, []string{"lean_retired_inline", "lean_string_data"}) {
		t.Fatalf("RetiredRemoved = %v", diffUnretired.RetiredRemoved)
	}
	if !slices.Equal(diffUnretired.InlineGained, []string{"lean_nat_hash"}) {
		t.Fatalf("InlineGained = %v", diffUnretired.InlineGained)
	}
	if !slices.Equal(diffUnretired.InlineLost, []string{"lean_lost_inline", "lean_retired_inline"}) {
		t.Fatalf("InlineLost = %v", diffUnretired.InlineLost)
	}
	if !slices.Equal(diffUnretired.InlineLostUnretired, []string{"lean_lost_inline"}) {
		t.Fatalf("InlineLostUnretired = %v, want [lean_lost_inline]", diffUnretired.InlineLostUnretired)
	}
	if len(diffUnretired.Changed) != 1 || diffUnretired.Changed[0].Name != "lean_nat_shiftl" || diffUnretired.Changed[0].After != "inline" {
		t.Fatalf("unexpected changed decls: %+v", diffUnretired.Changed)
	}

	// Case 2: lean_lost_inline IS retired -> InlineLostUnretired is empty.
	diffRetired := DiffSurfaces(fromSurf, toSurf, []string{"lean_string_data", "lean_retired_inline", "lean_lost_inline"})
	if len(diffRetired.InlineLostUnretired) != 0 {
		t.Fatalf("expected 0 unretired lost inline comparisons, got %v", diffRetired.InlineLostUnretired)
	}
}

func TestCompareGeneratedDir(t *testing.T) {
	dirA := t.TempDir()
	dirB := t.TempDir()

	write := func(dir, name, content string) {
		t.Helper()
		if err := os.WriteFile(filepath.Join(dir, name), []byte(content), 0o600); err != nil {
			t.Fatal(err)
		}
	}

	write(dirA, "surface.json", `{"ok":true}`)
	write(dirB, "surface.json", `{"ok":true}`)
	write(dirA, "lean.gen.go", "package liblean\n")
	write(dirB, "lean.gen.go", "package liblean\n")
	write(dirA, "inline_test.go", "hand-written A")
	write(dirB, "inline_test.go", "hand-written B")

	diffs, err := CompareGeneratedDir(dirA, dirB)
	if err != nil {
		t.Fatalf("CompareGeneratedDir: %v", err)
	}
	if len(diffs) != 0 {
		t.Fatalf("expected 0 diffs (hand-written files ignored), got %v", diffs)
	}

	write(dirB, "lean.gen.go", "package liblean // changed\n")
	write(dirB, "extra.gen_test.go", "package liblean\n")
	diffs, err = CompareGeneratedDir(dirA, dirB)
	if err != nil {
		t.Fatalf("CompareGeneratedDir: %v", err)
	}
	want := []string{"extra.gen_test.go", "lean.gen.go"}
	if !slices.Equal(diffs, want) {
		t.Fatalf("diffs = %v, want %v", diffs, want)
	}
}

func TestValidateLibgenDir(t *testing.T) {
	if err := ValidateLibgenDir(""); err == nil {
		t.Fatal("ValidateLibgenDir('') succeeded, want error")
	}
	if err := ValidateLibgenDir(filepath.Join(t.TempDir(), "missing")); err == nil {
		t.Fatal("ValidateLibgenDir(missing) succeeded, want error")
	}

	// File instead of directory.
	f := filepath.Join(t.TempDir(), "notadir")
	if err := os.WriteFile(f, []byte("x"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := ValidateLibgenDir(f); err == nil {
		t.Fatal("ValidateLibgenDir(file) succeeded, want error")
	}

	// Missing go.mod.
	noMod := t.TempDir()
	if err := ValidateLibgenDir(noMod); err == nil {
		t.Fatal("ValidateLibgenDir(no go.mod) succeeded, want error")
	}

	// Missing cmd/gen-lean.
	noGen := t.TempDir()
	if err := os.WriteFile(filepath.Join(noGen, "go.mod"), []byte("module x\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := ValidateLibgenDir(noGen); err == nil {
		t.Fatal("ValidateLibgenDir(no cmd/gen-lean) succeeded, want error")
	}

	// cmd/gen-lean without -profile flag.
	noProfile := t.TempDir()
	if err := os.WriteFile(filepath.Join(noProfile, "go.mod"), []byte("module x\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Join(noProfile, "cmd", "gen-lean"), 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(noProfile, "cmd", "gen-lean", "main.go"), []byte(`package main; func main() {}`), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := ValidateLibgenDir(noProfile); err == nil {
		t.Fatal("ValidateLibgenDir(no -profile) succeeded, want error")
	}

	// Valid libgen checkout.
	valid := t.TempDir()
	if err := os.WriteFile(filepath.Join(valid, "go.mod"), []byte("module x\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Join(valid, "cmd", "gen-lean"), 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(valid, "cmd", "gen-lean", "main.go"), []byte(`package main; var _ = flag.String("profile", "", "")`), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := ValidateLibgenDir(valid); err != nil {
		t.Fatalf("ValidateLibgenDir(valid) error: %v", err)
	}
}

func TestParseNativeTestJSON(t *testing.T) {
	const mod = "github.com/tmc/golean"
	rootReq := []string{"TestVersion", "TestString"}
	libReq := []string{"TestSymbols", "TestInline"}
	inlineReq := []string{"lean_box", "lean_nat_hash"}

	type event struct {
		Action  string `json:"Action"`
		Package string `json:"Package"`
		Test    string `json:"Test,omitempty"`
	}
	encode := func(evs ...event) *bytes.Buffer {
		var buf bytes.Buffer
		enc := json.NewEncoder(&buf)
		for _, ev := range evs {
			if err := enc.Encode(ev); err != nil {
				t.Fatal(err)
			}
		}
		return &buf
	}

	baseEvents := []event{
		{Action: "pass", Package: mod, Test: "TestVersion"},
		{Action: "pass", Package: mod, Test: "TestString"},
		{Action: "pass", Package: mod + "/liblean", Test: "TestSymbols"},
		{Action: "pass", Package: mod + "/liblean", Test: "TestInline"},
		{Action: "pass", Package: mod + "/liblean", Test: "TestInline/lean_box"},
		{Action: "pass", Package: mod + "/liblean", Test: "TestInline/lean_nat_hash"},
	}

	t.Run("all_pass", func(t *testing.T) {
		res, err := ParseNativeTestJSON(encode(baseEvents...), mod, rootReq, libReq, inlineReq)
		if err != nil {
			t.Fatal(err)
		}
		if res.Status != StatusPassed {
			t.Fatalf("status = %s, want passed (%+v)", res.Status, res)
		}
		if res.Root.Passed != 2 || res.Liblean.Passed != 2 || res.Inline.Passed != 2 {
			t.Fatalf("unexpected pass counts: %+v", res)
		}
	})

	t.Run("silent_skip_missing_inline_subtest", func(t *testing.T) {
		// Omit TestInline/lean_nat_hash completely: must fail!
		evs := slices.Clone(baseEvents[:len(baseEvents)-1])
		res, err := ParseNativeTestJSON(encode(evs...), mod, rootReq, libReq, inlineReq)
		if err != nil {
			t.Fatal(err)
		}
		if res.Status != StatusFailed {
			t.Fatalf("status = %s, want failed on silent missing inline subtest", res.Status)
		}
		if res.Inline.Passed != 1 || res.Inline.Expected != 2 {
			t.Fatalf("inline counts = %+v", res.Inline)
		}
		wantMissing := []string{mod + "/liblean.TestInline/lean_nat_hash"}
		if !slices.Equal(res.MissingRequired, wantMissing) {
			t.Fatalf("MissingRequired = %v, want %v", res.MissingRequired, wantMissing)
		}
	})

	t.Run("explicit_skip_inline_subtest", func(t *testing.T) {
		evs := slices.Clone(baseEvents)
		evs[len(evs)-1].Action = "skip"
		res, err := ParseNativeTestJSON(encode(evs...), mod, rootReq, libReq, inlineReq)
		if err != nil {
			t.Fatal(err)
		}
		if res.Status != StatusFailed {
			t.Fatalf("status = %s, want failed on skipped inline subtest", res.Status)
		}
		if res.Inline.Skipped != 1 || len(res.SkippedTests) != 1 || len(res.MissingRequired) != 1 {
			t.Fatalf("unexpected skip accounting: %+v", res)
		}
	})

	t.Run("explicit_fail_root_and_inline", func(t *testing.T) {
		evs := slices.Clone(baseEvents)
		evs[0].Action = "fail"
		evs[len(evs)-1].Action = "fail"
		res, err := ParseNativeTestJSON(encode(evs...), mod, rootReq, libReq, inlineReq)
		if err != nil {
			t.Fatal(err)
		}
		if res.Status != StatusFailed {
			t.Fatalf("status = %s, want failed", res.Status)
		}
		if res.Root.Failed != 1 || res.Inline.Failed != 1 || len(res.FailedTests) != 2 {
			t.Fatalf("unexpected fail accounting: %+v", res)
		}
	})

	t.Run("package_level_fail", func(t *testing.T) {
		evs := append(slices.Clone(baseEvents), event{Action: "fail", Package: mod + "/liblean"})
		res, err := ParseNativeTestJSON(encode(evs...), mod, rootReq, libReq, inlineReq)
		if err != nil {
			t.Fatal(err)
		}
		if res.Status != StatusFailed || len(res.FailedTests) != 1 {
			t.Fatalf("expected package-level failure, got %+v", res)
		}
	})

	t.Run("malformed_json", func(t *testing.T) {
		if _, err := ParseNativeTestJSON(strings.NewReader("{bad json"), mod, rootReq, libReq, inlineReq); err == nil {
			t.Fatal("expected parse error for malformed JSON")
		}
	})
}

func TestClassifyDeclDiff(t *testing.T) {
	t.Run("nil_report", func(t *testing.T) {
		got := ClassifyDeclDiff(nil, nil, nil)
		if got.Status != StatusFailed {
			t.Fatalf("status = %s, want failed", got.Status)
		}
	})

	t.Run("clean_unchanged", func(t *testing.T) {
		rep := &leandiff.Report{
			Complete: true,
			Summary:  leandiff.Summary{ComparedCount: 5, VerifiedUnchangedCount: 5, Categories: map[leandiff.Category]int{}},
		}
		got := ClassifyDeclDiff(rep, nil, nil)
		if got.Status != StatusPassed || len(got.Regressions) != 0 || len(got.StdlibExternChurn) != 0 {
			t.Fatalf("got %+v, want StatusPassed with 0 regressions/churn", got)
		}
	})

	t.Run("stdlib_extern_deps_churn_and_verified_unknown_coverage", func(t *testing.T) {
		beforeSnap := &leandiff.Snapshot{
			Records: []leandiff.Record{
				{
					Module: "Hello",
					Name:   "Hello.add_zero",
					DependencyModules: map[string]string{
						"ByteArray.emptyWithCapacity": "Init.Data.ByteArray.Basic",
						"ByteArray.push":              "Init.Data.ByteArray.Basic",
						"Nat.add":                     "Init.Prelude",
					},
				},
				{
					Module: "Hello",
					Name:   "Hello.even",
					DependencyModules: map[string]string{
						"Init.Data.Foo": "Init.Data.Nat.Basic",
					},
				},
			},
		}
		afterSnap := &leandiff.Snapshot{
			Records: []leandiff.Record{
				{
					Module: "Hello",
					Name:   "Hello.add_zero",
					DependencyModules: map[string]string{
						"Nat.add": "Init.Prelude",
					},
				},
				{
					Module: "Hello",
					Name:   "Hello.even",
					DependencyModules: map[string]string{
						"Init.Data.Bar": "Init.Data.Nat.Basic",
					},
				},
			},
		}
		rep := &leandiff.Report{
			Complete:            false,
			Status:              leandiff.StatusIncomplete,
			UnavailableEvidence: []string{"external_dependencies"},
			Modules: []leandiff.ModuleDiff{
				{Module: "Hello", BuildSHA256Changed: true},
			},
			Summary: leandiff.Summary{
				ComparedCount: 2,
				Categories: map[leandiff.Category]int{
					leandiff.CategoryTrustFlagChange: 2,
					leandiff.CategoryUnknownCoverage: 1,
				},
			},
			Declarations: []leandiff.DeclDiff{
				{
					Module: "Hello",
					Name:   "Hello.add_zero",
					Categories: []leandiff.Category{
						leandiff.CategoryTrustFlagChange,
						leandiff.CategoryUnknownCoverage,
					},
					TrustChanges:        []string{"externDeps: [ByteArray.emptyWithCapacity, ByteArray.push] -> []"},
					UnverifiedDeps:      []string{"Nat.add"},
					UnavailableEvidence: []string{"external_dependencies"},
				},
				{
					Module:       "Hello",
					Name:         "Hello.even",
					Categories:   []leandiff.Category{leandiff.CategoryTrustFlagChange},
					TrustChanges: []string{"externDeps: [Init.Data.Foo] -> [Init.Data.Bar]"},
				},
			},
		}
		got := ClassifyDeclDiff(rep, beforeSnap, afterSnap)
		if got.Status != StatusExpectedChange {
			t.Fatalf("status = %s, want expected_change (regressions=%+v incomplete=%+v)", got.Status, got.Regressions, got.IncompleteCoverage)
		}
		if len(got.Regressions) != 0 || len(got.IncompleteCoverage) != 0 {
			t.Fatalf("expected 0 regressions/incomplete, got reg=%+v inc=%+v", got.Regressions, got.IncompleteCoverage)
		}
		if len(got.StdlibExternChurn) != 2 {
			t.Fatalf("expected 2 stdlib churn entries, got %+v", got.StdlibExternChurn)
		}
		if !slices.Equal(got.StdlibExternChurn[0].RemovedDeps, []string{"ByteArray.emptyWithCapacity", "ByteArray.push"}) {
			t.Fatalf("unexpected removed deps: %+v", got.StdlibExternChurn[0])
		}
		if len(got.ExcludedStdlibCoverage) != 1 || !slices.Equal(got.ExcludedStdlibCoverage[0].StdlibModules, []string{"Init.Prelude"}) {
			t.Fatalf("unexpected ExcludedStdlibCoverage: %+v", got.ExcludedStdlibCoverage)
		}
		if len(got.Disclosures) == 0 || !strings.Contains(got.Disclosures[0], "Init.Prelude") {
			t.Fatalf("expected explicit stdlib disclosure, got %v", got.Disclosures)
		}
		if !slices.Equal(got.BuildSHA256ChangedMod, []string{"Hello"}) {
			t.Fatalf("BuildSHA256ChangedMod = %v", got.BuildSHA256ChangedMod)
		}
	})

	t.Run("unattributed_init_extern_dep_not_waived", func(t *testing.T) {
		rep := &leandiff.Report{
			Complete: true,
			Summary:  leandiff.Summary{ComparedCount: 1, ChangedCount: 1, Categories: map[leandiff.Category]int{leandiff.CategoryTrustFlagChange: 1}},
			Declarations: []leandiff.DeclDiff{{
				Module:       "Local",
				Name:         "Local.even",
				Categories:   []leandiff.Category{leandiff.CategoryTrustFlagChange},
				TrustChanges: []string{"externDeps: [Init.Data.Foo] -> [Init.Data.Bar]"},
			}},
		}
		got := ClassifyDeclDiff(rep, nil, nil)
		if got.Status != StatusFailed || len(got.Regressions) != 1 {
			t.Fatalf("unattributed Init.* externDeps must not be waived: got %+v", got)
		}
	})

	regressionCases := []struct {
		name string
		decl leandiff.DeclDiff
		snap *leandiff.Snapshot
	}{
		{
			name: "added",
			decl: leandiff.DeclDiff{Module: "Hello", Name: "Hello.extra", Categories: []leandiff.Category{leandiff.CategoryAdded}},
		},
		{
			name: "removed",
			decl: leandiff.DeclDiff{Module: "Hello", Name: "Hello.gone", Categories: []leandiff.Category{leandiff.CategoryRemoved}},
		},
		{
			name: "kind_changed",
			decl: leandiff.DeclDiff{Module: "Hello", Name: "Hello.k", BeforeKind: "def", AfterKind: "axiom", Categories: []leandiff.Category{leandiff.CategoryKindChanged}},
		},
		{
			name: "structural_type_change",
			decl: leandiff.DeclDiff{Module: "Hello", Name: "Hello.t", Categories: []leandiff.Category{leandiff.CategoryStructuralTypeChange}},
		},
		{
			name: "definition_body_change",
			decl: leandiff.DeclDiff{Module: "Hello", Name: "Hello.d", Categories: []leandiff.Category{leandiff.CategoryDefinitionBodyChange}},
		},
		{
			name: "proof_body_change",
			decl: leandiff.DeclDiff{Module: "Hello", Name: "Hello.p", Categories: []leandiff.Category{leandiff.CategoryProofBodyChange}},
		},
		{
			name: "axiom_added",
			decl: leandiff.DeclDiff{Module: "Hello", Name: "Hello.ax", AddedAxioms: []string{"sorryAx"}, Categories: []leandiff.Category{leandiff.CategoryAxiomAdded}},
		},
		{
			name: "changed_definition_behind_theorem",
			decl: leandiff.DeclDiff{Module: "Hello", Name: "Hello.thm", ChangedDeps: []string{"Hello.d"}, Categories: []leandiff.Category{leandiff.CategoryChangedDefinitionBehindTheorem}},
		},
		{
			name: "direct_unsafe_trust_flag",
			decl: leandiff.DeclDiff{
				Module:       "Hello",
				Name:         "Hello.u",
				Categories:   []leandiff.Category{leandiff.CategoryTrustFlagChange},
				TrustChanges: []string{"unsafe: false -> true"},
			},
		},
		{
			name: "non_stdlib_extern_dep",
			decl: leandiff.DeclDiff{
				Module:       "Hello",
				Name:         "Hello.ffi",
				Categories:   []leandiff.Category{leandiff.CategoryTrustFlagChange},
				TrustChanges: []string{"externDeps: [] -> [Hello.customExtern]"},
			},
			snap: &leandiff.Snapshot{
				Records: []leandiff.Record{{
					Module:            "Hello",
					Name:              "Hello.ffi",
					DependencyModules: map[string]string{"Hello.customExtern": "Hello"},
				}},
			},
		},
	}

	for _, tc := range regressionCases {
		t.Run("regression_"+tc.name, func(t *testing.T) {
			rep := &leandiff.Report{
				Complete:     true,
				Summary:      leandiff.Summary{ComparedCount: 1, ChangedCount: 1, Categories: map[leandiff.Category]int{}},
				Declarations: []leandiff.DeclDiff{tc.decl},
			}
			got := ClassifyDeclDiff(rep, tc.snap, tc.snap)
			if got.Status != StatusFailed {
				t.Fatalf("case %s: status = %s, want failed", tc.name, got.Status)
			}
			if len(got.Regressions) != 1 {
				t.Fatalf("case %s: regressions = %+v, want 1", tc.name, got.Regressions)
			}
		})
	}
}

func TestClassifyDeclDiffIncompleteAndOriginEvidence(t *testing.T) {
	// Exact reproduction of independent-3-coverage.log cases plus additional
	// missing-evidence and unverified-dependency coverage gaps.
	incompleteCases := []struct {
		name          string
		rep           *leandiff.Report
		before, after *leandiff.Snapshot
		origin        *StdlibOriginEvidence
		wantSubstr    string
	}{
		{
			name: "missing_axioms_on_local_claim",
			rep: &leandiff.Report{
				Complete:            false,
				Status:              leandiff.StatusIncomplete,
				UnavailableEvidence: []string{"axioms"},
				Summary:             leandiff.Summary{ComparedCount: 1, Categories: map[leandiff.Category]int{leandiff.CategoryUnknownCoverage: 1}},
				Declarations: []leandiff.DeclDiff{{
					Module:              "Local",
					Name:                "Local.claim",
					Categories:          []leandiff.Category{leandiff.CategoryUnknownCoverage},
					UnavailableEvidence: []string{"axioms"},
				}},
			},
			wantSubstr: "axioms",
		},
		{
			name: "missing_body_on_local_claim",
			rep: &leandiff.Report{
				Complete:            false,
				Status:              leandiff.StatusIncomplete,
				UnavailableEvidence: []string{"body"},
				Summary:             leandiff.Summary{ComparedCount: 1, Categories: map[leandiff.Category]int{leandiff.CategoryUnknownCoverage: 1}},
				Declarations: []leandiff.DeclDiff{{
					Module:              "Local",
					Name:                "Local.claim",
					Categories:          []leandiff.Category{leandiff.CategoryUnknownCoverage},
					UnavailableEvidence: []string{"body"},
				}},
			},
			wantSubstr: "body",
		},
		{
			name: "missing_dependencies_kind_type_hashes_trust_flags",
			rep: &leandiff.Report{
				Complete:            false,
				Status:              leandiff.StatusIncomplete,
				UnavailableEvidence: []string{"dependencies", "kind", "trust_flags", "type_hashes"},
				Summary:             leandiff.Summary{ComparedCount: 1, Categories: map[leandiff.Category]int{leandiff.CategoryUnknownCoverage: 1}},
				Declarations: []leandiff.DeclDiff{{
					Module:              "Local",
					Name:                "Local.claim",
					Categories:          []leandiff.Category{leandiff.CategoryUnknownCoverage},
					UnavailableEvidence: []string{"dependencies", "kind", "trust_flags", "type_hashes"},
				}},
			},
			wantSubstr: "dependencies",
		},
		{
			name: "unresolved_local_helper_without_snapshots",
			rep: &leandiff.Report{
				Complete:            false,
				Status:              leandiff.StatusIncomplete,
				UnavailableEvidence: []string{"external_dependencies"},
				Summary:             leandiff.Summary{ComparedCount: 1, Categories: map[leandiff.Category]int{leandiff.CategoryUnknownCoverage: 1}},
				Declarations: []leandiff.DeclDiff{{
					Module:              "Local",
					Name:                "Local.claim",
					Categories:          []leandiff.Category{leandiff.CategoryUnknownCoverage},
					UnavailableEvidence: []string{"external_dependencies"},
					UnverifiedDeps:      []string{"Local.helper"},
				}},
			},
			wantSubstr: "Local.helper",
		},
		{
			name: "unresolved_local_helper_with_local_module_attribution",
			rep: &leandiff.Report{
				Complete:            false,
				Status:              leandiff.StatusIncomplete,
				UnavailableEvidence: []string{"external_dependencies"},
				Summary:             leandiff.Summary{ComparedCount: 1, Categories: map[leandiff.Category]int{leandiff.CategoryUnknownCoverage: 1}},
				Declarations: []leandiff.DeclDiff{{
					Module:              "Local",
					Name:                "Local.claim",
					Categories:          []leandiff.Category{leandiff.CategoryUnknownCoverage},
					UnavailableEvidence: []string{"external_dependencies"},
					UnverifiedDeps:      []string{"Local.helper"},
				}},
			},
			before: &leandiff.Snapshot{
				Records: []leandiff.Record{{
					Module:            "Local",
					Name:              "Local.claim",
					DependencyModules: map[string]string{"Local.helper": "Local.Helper"},
				}},
			},
			after: &leandiff.Snapshot{
				Records: []leandiff.Record{{
					Module:            "Local",
					Name:              "Local.claim",
					DependencyModules: map[string]string{"Local.helper": "Local.Helper"},
				}},
			},
			wantSubstr: "Local.helper",
		},
		{
			name: "unverified_init_foo_without_origin_evidence",
			rep: &leandiff.Report{
				Complete:            false,
				Status:              leandiff.StatusIncomplete,
				UnavailableEvidence: []string{"external_dependencies"},
				Summary:             leandiff.Summary{ComparedCount: 1, Categories: map[leandiff.Category]int{leandiff.CategoryUnknownCoverage: 1}},
				Declarations: []leandiff.DeclDiff{{
					Module:              "Local",
					Name:                "Local.claim",
					Categories:          []leandiff.Category{leandiff.CategoryUnknownCoverage},
					UnavailableEvidence: []string{"external_dependencies"},
					UnverifiedDeps:      []string{"Init.foo"},
				}},
			},
			wantSubstr: "Init.foo",
		},
		{
			name: "external_dependencies_without_unverified_deps_list",
			rep: &leandiff.Report{
				Complete:            false,
				Status:              leandiff.StatusIncomplete,
				UnavailableEvidence: []string{"external_dependencies"},
				Summary:             leandiff.Summary{ComparedCount: 1, Categories: map[leandiff.Category]int{leandiff.CategoryUnknownCoverage: 1}},
				Declarations: []leandiff.DeclDiff{{
					Module:              "Local",
					Name:                "Local.claim",
					Categories:          []leandiff.Category{leandiff.CategoryUnknownCoverage},
					UnavailableEvidence: []string{"external_dependencies"},
				}},
			},
			wantSubstr: "unverifiedDeps",
		},
		{
			name: "spoofed_init_module_outside_toolchain_lib_root",
			rep: &leandiff.Report{
				Complete:            false,
				Status:              leandiff.StatusIncomplete,
				UnavailableEvidence: []string{"external_dependencies"},
				Summary:             leandiff.Summary{ComparedCount: 1, Categories: map[leandiff.Category]int{leandiff.CategoryUnknownCoverage: 1}},
				Declarations: []leandiff.DeclDiff{{
					Module:              "Local",
					Name:                "Local.claim",
					Categories:          []leandiff.Category{leandiff.CategoryUnknownCoverage},
					UnavailableEvidence: []string{"external_dependencies"},
					UnverifiedDeps:      []string{"Init.Fake.sym"},
				}},
			},
			origin: &StdlibOriginEvidence{
				FromLibRoot:       "/toolchains/v4.36.0/lib/lean",
				ToLibRoot:         "/toolchains/v4.37.1/lib/lean",
				FromSymbolModules: map[string]string{"Init.Fake.sym": "Init.Fake"},
				ToSymbolModules:   map[string]string{"Init.Fake.sym": "Init.Fake"},
				VerifiedModules: map[string]StdlibModuleOrigin{
					"Init.Fake": {
						Module:    "Init.Fake",
						FromOlean: "/project/.lake/build/lib/lean/Init/Fake.olean",
						ToOlean:   "/project/.lake/build/lib/lean/Init/Fake.olean",
					},
				},
			},
			wantSubstr: "Init.Fake.sym",
		},
		{
			name: "verified_stdlib_dep_mixed_with_missing_axioms",
			rep: &leandiff.Report{
				Complete:            false,
				Status:              leandiff.StatusIncomplete,
				UnavailableEvidence: []string{"axioms", "external_dependencies"},
				Summary:             leandiff.Summary{ComparedCount: 1, Categories: map[leandiff.Category]int{leandiff.CategoryUnknownCoverage: 1}},
				Declarations: []leandiff.DeclDiff{{
					Module:              "Local",
					Name:                "Local.claim",
					Categories:          []leandiff.Category{leandiff.CategoryUnknownCoverage},
					UnavailableEvidence: []string{"axioms", "external_dependencies"},
					UnverifiedDeps:      []string{"Init.Data.Nat.Basic"},
				}},
			},
			origin: &StdlibOriginEvidence{
				FromLibRoot:       "/toolchains/v4.36.0/lib/lean",
				ToLibRoot:         "/toolchains/v4.37.1/lib/lean",
				FromSymbolModules: map[string]string{"Init.Data.Nat.Basic": "Init.Data.Nat.Basic"},
				ToSymbolModules:   map[string]string{"Init.Data.Nat.Basic": "Init.Data.Nat.Basic"},
				VerifiedModules: map[string]StdlibModuleOrigin{
					"Init.Data.Nat.Basic": {
						Module:    "Init.Data.Nat.Basic",
						FromOlean: "/toolchains/v4.36.0/lib/lean/Init/Data/Nat/Basic.olean",
						ToOlean:   "/toolchains/v4.37.1/lib/lean/Init/Data/Nat/Basic.olean",
					},
				},
			},
			wantSubstr: "axioms",
		},
		{
			name: "report_level_incomplete_without_declarations",
			rep: &leandiff.Report{
				Complete:            false,
				Status:              leandiff.StatusIncomplete,
				UnavailableEvidence: []string{"axioms"},
				Summary:             leandiff.Summary{ComparedCount: 1, Categories: map[leandiff.Category]int{}},
			},
			wantSubstr: "axioms",
		},
	}

	for _, tc := range incompleteCases {
		t.Run(tc.name, func(t *testing.T) {
			var got DeclDiffComparison
			if tc.origin != nil {
				got = ClassifyDeclDiffWithOrigin(tc.rep, tc.before, tc.after, tc.origin)
			} else {
				got = ClassifyDeclDiff(tc.rep, tc.before, tc.after)
			}
			if got.Status != StatusIncomplete {
				t.Fatalf("status = %s, want %s (comp=%+v)", got.Status, StatusIncomplete, got)
			}
			if len(got.IncompleteCoverage) == 0 {
				t.Fatalf("expected non-empty IncompleteCoverage, got %+v", got)
			}
			if tc.wantSubstr != "" && !strings.Contains(got.IncompleteCoverage[0].Reason, tc.wantSubstr) {
				t.Fatalf("incomplete reason = %q, want substring %q", got.IncompleteCoverage[0].Reason, tc.wantSubstr)
			}

			// Verify rollup into Report verdict and strict/non-strict exit codes.
			rep := &Report{
				From: "v4.36.0",
				To:   "v4.37.1",
				Phases: []PhaseReport{{
					ID:     "declaration_diff",
					Name:   "Declaration Diff (leandiff)",
					Checks: []Check{{Name: "leandiff_compare", Status: got.Status, Summary: "incomplete"}},
				}},
				DeclDiff: &got,
			}
			FinalizeReport(rep)
			if rep.Verdict != VerdictIncompleteCoverage {
				t.Fatalf("verdict = %s, want %s", rep.Verdict, VerdictIncompleteCoverage)
			}
			if !rep.HasIncomplete() || rep.Summary.Incomplete != 1 {
				t.Fatalf("expected Summary.Incomplete=1, got %+v", rep.Summary)
			}
			if rep.ExitCode(true) != 1 {
				t.Fatalf("ExitCode(strict=true) = %d, want 1", rep.ExitCode(true))
			}
			if rep.ExitCode(false) != 2 {
				t.Fatalf("ExitCode(strict=false) = %d, want 2", rep.ExitCode(false))
			}
		})
	}

	t.Run("verified_stdlib_dep_allowed_with_disclosure", func(t *testing.T) {
		rep := &leandiff.Report{
			Complete:            false,
			Status:              leandiff.StatusIncomplete,
			UnavailableEvidence: []string{"external_dependencies"},
			Summary:             leandiff.Summary{ComparedCount: 1, Categories: map[leandiff.Category]int{leandiff.CategoryUnknownCoverage: 1}},
			Declarations: []leandiff.DeclDiff{{
				Module:              "Local",
				Name:                "Local.claim",
				Categories:          []leandiff.Category{leandiff.CategoryUnknownCoverage},
				UnavailableEvidence: []string{"external_dependencies"},
				UnverifiedDeps:      []string{"Init.Data.Nat.Basic"},
			}},
		}
		origin := &StdlibOriginEvidence{
			FromLibRoot:       "/toolchains/v4.36.0/lib/lean",
			ToLibRoot:         "/toolchains/v4.37.1/lib/lean",
			FromSymbolModules: map[string]string{"Init.Data.Nat.Basic": "Init.Data.Nat.Basic"},
			ToSymbolModules:   map[string]string{"Init.Data.Nat.Basic": "Init.Data.Nat.Basic"},
			VerifiedModules: map[string]StdlibModuleOrigin{
				"Init.Data.Nat.Basic": {
					Module:    "Init.Data.Nat.Basic",
					FromOlean: "/toolchains/v4.36.0/lib/lean/Init/Data/Nat/Basic.olean",
					ToOlean:   "/toolchains/v4.37.1/lib/lean/Init/Data/Nat/Basic.olean",
				},
			},
		}

		got := ClassifyDeclDiffWithOrigin(rep, nil, nil, origin)
		if got.Status != StatusExpectedChange {
			t.Fatalf("status = %s, want %s (incomplete=%+v)", got.Status, StatusExpectedChange, got.IncompleteCoverage)
		}
		if len(got.IncompleteCoverage) != 0 || len(got.MissingEvidence) != 0 {
			t.Fatalf("expected 0 incomplete/missing, got inc=%+v miss=%v", got.IncompleteCoverage, got.MissingEvidence)
		}
		if len(got.ExcludedStdlibCoverage) != 1 || !slices.Equal(got.ExcludedStdlibCoverage[0].ExcludedDeps, []string{"Init.Data.Nat.Basic"}) {
			t.Fatalf("unexpected ExcludedStdlibCoverage: %+v", got.ExcludedStdlibCoverage)
		}
		if len(got.StdlibOrigins) != 1 || got.StdlibOrigins[0].Module != "Init.Data.Nat.Basic" {
			t.Fatalf("unexpected StdlibOrigins: %+v", got.StdlibOrigins)
		}
		if len(got.Disclosures) == 0 || !strings.Contains(got.Disclosures[0], "Init.Data.Nat.Basic") {
			t.Fatalf("expected explicit disclosure mentioning Init.Data.Nat.Basic, got %v", got.Disclosures)
		}

		r := &Report{
			From: "v4.36.0",
			To:   "v4.37.1",
			Phases: []PhaseReport{{
				ID:     "declaration_diff",
				Name:   "Declaration Diff (leandiff)",
				Checks: []Check{{Name: "leandiff_compare", Status: got.Status, Summary: "verified stdlib exclusion"}},
			}},
			DeclDiff:    &got,
			Disclosures: got.Disclosures,
		}
		FinalizeReport(r)
		if r.Verdict != VerdictPassedWithExpectedChanges {
			t.Fatalf("verdict = %s, want %s", r.Verdict, VerdictPassedWithExpectedChanges)
		}
		if r.ExitCode(true) != 0 || r.ExitCode(false) != 0 {
			t.Fatalf("exit codes = (%d, %d), want (0, 0)", r.ExitCode(false), r.ExitCode(true))
		}
	})
}

func TestSampleDiffHelpers(t *testing.T) {
	t.Run("env_summaries", func(t *testing.T) {
		from := map[string][]environment.Summary{
			"Hello": {
				{Name: "Hello.f", Kind: "def", Type: "Nat -> Nat", Axioms: []string{"propext"}, Provenance: environment.Provenance{BuildSHA256: "sha1"}},
			},
		}
		toSame := map[string][]environment.Summary{
			"Hello": {
				{Name: "Hello.f", Kind: "def", Type: "Nat -> Nat", Axioms: []string{"propext"}, Provenance: environment.Provenance{BuildSHA256: "sha2"}},
			},
		}
		d := DiffEnvironmentSummaries(from, toSame)
		if d.HasRegressions() || !d.BuildSHA256Changed {
			t.Fatalf("expected buildSHA256-only delta, got %+v", d)
		}

		toDrift := map[string][]environment.Summary{
			"Hello": {
				{Name: "Hello.f", Kind: "theorem", Type: "Prop", Axioms: []string{"sorryAx"}},
				{Name: "Hello.g", Kind: "def", Type: "Nat"},
			},
		}
		d2 := DiffEnvironmentSummaries(from, toDrift)
		if !d2.HasRegressions() || len(d2.Added) != 1 || len(d2.KindMismatches) != 1 || len(d2.TypeMismatches) != 1 || len(d2.AxiomMismatches) != 1 {
			t.Fatalf("expected full regression diff, got %+v", d2)
		}
	})

	t.Run("compiler_descriptions", func(t *testing.T) {
		nat := compiler.LeanType{Kind: "const", Name: "Nat"}
		u64 := compiler.LeanType{Kind: "const", Name: "UInt64"}
		from := map[string]*compiler.Description{
			"Hello": {
				Exports: []compiler.Export{{Decl: "Hello.add", Export: "hello_add", Params: []compiler.Param{{Name: "a", Type: nat}}, Ret: nat}},
				Types:   []compiler.TypeDef{{Name: "Hello.Pair", IR: "object", Structure: true}},
			},
		}
		if d := DiffCompilerDescriptions(from, from); d.HasChanges() {
			t.Fatalf("identical compiler descriptions reported changes: %+v", d)
		}
		to := map[string]*compiler.Description{
			"Hello": {
				Exports: []compiler.Export{{Decl: "Hello.add", Export: "hello_add", Params: []compiler.Param{{Name: "a", Type: u64}}, Ret: u64}},
				Types:   []compiler.TypeDef{{Name: "Hello.Pair", IR: "uint64", Structure: true}},
			},
		}
		d := DiffCompilerDescriptions(from, to)
		if !d.HasChanges() || len(d.ChangedExport) != 1 || len(d.LayoutChanges) != 1 {
			t.Fatalf("expected export & layout change, got %+v", d)
		}
	})

	t.Run("leanvet_reports", func(t *testing.T) {
		clean := &vet.Report{Coverage: vet.Coverage{Complete: true}}
		warn := &vet.Report{Coverage: vet.Coverage{Complete: true}, Summary: vet.Summary{Warning: 1, Total: 1}}
		errRep := &vet.Report{Coverage: vet.Coverage{Complete: true}, Summary: vet.Summary{Error: 1, Total: 1}}
		incomplete := &vet.Report{Coverage: vet.Coverage{Complete: false}}

		if d := CompareLeanvetReports(clean, warn); d.HasRegression || d.NewWarning != 1 {
			t.Fatalf("warn-only delta should not be regression: %+v", d)
		}
		if d := CompareLeanvetReports(clean, errRep); !d.HasRegression || d.NewError != 1 {
			t.Fatalf("new error should be regression: %+v", d)
		}
		if d := CompareLeanvetReports(clean, incomplete); !d.HasRegression {
			t.Fatalf("incomplete coverage should be regression: %+v", d)
		}
	})
}

func TestIsTrustedSampleAndCopySampleTree(t *testing.T) {
	repo := t.TempDir()
	hello := filepath.Join(repo, "examples", "hello")
	if err := os.MkdirAll(hello, 0o700); err != nil {
		t.Fatal(err)
	}
	ext := t.TempDir()

	if ok, _ := IsTrustedSample(repo, hello, false); !ok {
		t.Fatal("built-in examples/hello should be trusted by default")
	}
	if ok, reason := IsTrustedSample(repo, ext, false); ok || !strings.Contains(reason, "-trust-sample") {
		t.Fatalf("external sample without trustSample: ok=%t reason=%q", ok, reason)
	}
	if ok, _ := IsTrustedSample(repo, ext, true); !ok {
		t.Fatal("external sample with trustSample=true should be trusted")
	}
	if ok, _ := IsTrustedSample(repo, "", true); ok {
		t.Fatal("empty sample path should not be trusted")
	}

	// Verify CopySampleTree excludes .lake and .git, rewrites lean-toolchain in dst, and never modifies src.
	src := t.TempDir()
	for rel, body := range map[string]string{
		"lakefile.toml":           "name = \"hello\"\n",
		"Hello.lean":              "def x := 1\n",
		"lean-toolchain":          "leanprover/lean4:v4.36.0\n",
		".lake/build/stale.olean": "stale",
		".git/HEAD":               "ref: refs/heads/main\n",
	} {
		full := filepath.Join(src, rel)
		if err := os.MkdirAll(filepath.Dir(full), 0o700); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(full, []byte(body), 0o600); err != nil {
			t.Fatal(err)
		}
	}

	dst := filepath.Join(t.TempDir(), "copy")
	if err := CopySampleTree(src, dst, "", "v4.37.1"); err != nil {
		t.Fatalf("CopySampleTree: %v", err)
	}
	gotPin, err := os.ReadFile(filepath.Join(dst, "lean-toolchain"))
	if err != nil {
		t.Fatal(err)
	}
	if string(gotPin) != "leanprover/lean4:v4.37.1\n" {
		t.Fatalf("dst lean-toolchain = %q", gotPin)
	}
	srcPin, err := os.ReadFile(filepath.Join(src, "lean-toolchain"))
	if err != nil {
		t.Fatal(err)
	}
	if string(srcPin) != "leanprover/lean4:v4.36.0\n" {
		t.Fatalf("src lean-toolchain mutated to %q", srcPin)
	}
	if _, err := os.Stat(filepath.Join(dst, ".lake")); !os.IsNotExist(err) {
		t.Fatal(".lake should not be copied")
	}
	if _, err := os.Stat(filepath.Join(dst, ".git")); !os.IsNotExist(err) {
		t.Fatal(".git should not be copied")
	}
	if err := CopySampleTree(src, filepath.Join(t.TempDir(), "bad"), "", "not-a-release"); err == nil {
		t.Fatal("CopySampleTree accepted invalid release")
	}
}

func TestCopySampleIsolation(t *testing.T) {
	src, dst := t.TempDir(), t.TempDir()
	if err := os.WriteFile(filepath.Join(src, ".git"), []byte("gitdir: /checkout/worktrees/test\n"), 0600); err != nil {
		t.Fatal(err)
	}
	if err := CopySampleTree(src, dst, "", "v4.37.1"); err != nil {
		t.Fatal(err)
	}
	if _, err := os.Lstat(filepath.Join(dst, ".git")); !os.IsNotExist(err) {
		t.Fatalf("copied worktree link: %v", err)
	}
	if err := CopySampleTree(src, src, "", "v4.37.1"); err == nil {
		t.Fatal("accepted destination inside source")
	}
	if err := os.Symlink("missing.lean", filepath.Join(src, "Test.lean")); err != nil {
		t.Fatal(err)
	}
	if err := CopySampleTree(src, dst, "", "v4.37.1"); err == nil || !strings.Contains(err.Error(), "Test.lean") {
		t.Fatalf("expected unsupported symlink error, got %v", err)
	}
}

func TestRollupAndExitCodes(t *testing.T) {
	if got := RollupStatus(nil); got != StatusSkipped {
		t.Fatalf("RollupStatus(nil) = %s, want skipped", got)
	}
	if got := RollupStatus([]Check{{Status: StatusPassed}, {Status: StatusExpectedChange}, {Status: StatusMissingPrerequisite}, {Status: StatusIncomplete}, {Status: StatusFailed}}); got != StatusFailed {
		t.Fatalf("RollupStatus(with failed) = %s, want failed", got)
	}
	if got := RollupStatus([]Check{{Status: StatusPassed}, {Status: StatusExpectedChange}, {Status: StatusMissingPrerequisite}, {Status: StatusIncomplete}}); got != StatusIncomplete {
		t.Fatalf("RollupStatus(with incomplete) = %s, want incomplete", got)
	}
	if got := RollupStatus([]Check{{Status: StatusPassed}, {Status: StatusExpectedChange}, {Status: StatusMissingPrerequisite}}); got != StatusMissingPrerequisite {
		t.Fatalf("RollupStatus(with missing) = %s, want missing_prerequisite", got)
	}
	if got := RollupStatus([]Check{{Status: StatusPassed}, {Status: StatusExpectedChange}, {Status: StatusSkipped}}); got != StatusExpectedChange {
		t.Fatalf("RollupStatus(with expected_change) = %s, want expected_change", got)
	}
	if got := RollupStatus([]Check{{Status: StatusPassed}, {Status: StatusSkipped}}); got != StatusPassed {
		t.Fatalf("RollupStatus(passed+skipped) = %s, want passed", got)
	}

	var nilRep *Report
	if nilRep.ExitCode(false) != 2 || nilRep.ExitCode(true) != 2 {
		t.Fatalf("nil report exit codes must be 2")
	}
	incompleteRep := &Report{Summary: Summary{Incomplete: 1}}
	if !incompleteRep.HasIncomplete() {
		t.Fatal("expected HasIncomplete=true")
	}
	if incompleteRep.ExitCode(false) != 2 || incompleteRep.ExitCode(true) != 1 {
		t.Fatalf("incomplete exit codes: non-strict=%d strict=%d", incompleteRep.ExitCode(false), incompleteRep.ExitCode(true))
	}
	missingRep := &Report{Summary: Summary{MissingPrerequisite: 1}}
	if missingRep.ExitCode(false) != 2 || missingRep.ExitCode(true) != 1 {
		t.Fatalf("missing prereq exit codes: non-strict=%d strict=%d", missingRep.ExitCode(false), missingRep.ExitCode(true))
	}
	failedRep := &Report{Summary: Summary{Failed: 1, Incomplete: 1, MissingPrerequisite: 1}}
	if failedRep.ExitCode(false) != 1 || failedRep.ExitCode(true) != 1 {
		t.Fatalf("failed report exit codes must be 1")
	}
	okRep := &Report{Summary: Summary{Passed: 2, ExpectedChange: 1, Skipped: 1}}
	if okRep.ExitCode(false) != 0 || okRep.ExitCode(true) != 0 {
		t.Fatalf("ok report exit codes must be 0")
	}
}

func TestSafetyMissingPrerequisitesAndUntrustedSample(t *testing.T) {
	repo := repoRootForTest(t)

	// Isolate ELAN_HOME to a fresh empty directory so no local toolchains exist
	// and verify rehearse NEVER fetches anything into it.
	fakeElan := t.TempDir()
	t.Setenv("ELAN_HOME", fakeElan)

	// External sample outside RepoRoot/examples/hello.
	extSample := t.TempDir()
	if err := os.WriteFile(filepath.Join(extSample, "lakefile.toml"), []byte("name = \"ext\"\n[[lean_lib]]\nname = \"Ext\"\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(extSample, "Ext.lean"), []byte("def x := 1\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(extSample, "lean-toolchain"), []byte("leanprover/lean4:v4.36.0\n"), 0o600); err != nil {
		t.Fatal(err)
	}

	rep, err := Run(context.Background(), Options{
		RepoRoot:      repo,
		From:          "v4.98.0",
		To:            "v4.99.0",
		LibgenDir:     filepath.Join(t.TempDir(), "nonexistent-libgen"),
		SampleDir:     extSample,
		SampleModules: []string{"Ext"},
		TrustSample:   false,
	})
	if err != nil {
		t.Fatalf("Run returned unexpected setup error: %v", err)
	}

	// Verify ELAN_HOME was NOT created/populated (no fetch attempted).
	entries, err := os.ReadDir(fakeElan)
	if err != nil {
		t.Fatal(err)
	}
	if len(entries) != 0 {
		t.Fatalf("ELAN_HOME was modified (%d entries); rehearse must never fetch toolchains", len(entries))
	}

	if rep.Verdict != VerdictIncompletePrerequisites {
		t.Fatalf("verdict = %s, want %s", rep.Verdict, VerdictIncompletePrerequisites)
	}
	if rep.Summary.Failed != 0 {
		t.Fatalf("expected 0 failed checks, got %d", rep.Summary.Failed)
	}
	if rep.Summary.MissingPrerequisite == 0 {
		t.Fatal("expected missing_prerequisite checks for absent toolchains and invalid libgen")
	}
	if rep.ExitCode(false) != 2 || rep.ExitCode(true) != 1 {
		t.Fatalf("exit codes = (%d, %d), want (2, 1)", rep.ExitCode(false), rep.ExitCode(true))
	}
	if rep.Profiles.From.Origin != OriginMissing || rep.Profiles.To.Origin != OriginMissing {
		t.Fatalf("expected OriginMissing on both sides, got %s / %s", rep.Profiles.From.Origin, rep.Profiles.To.Origin)
	}

	// Verify untrusted external sample was refused/skipped without touching extSample.
	if rep.Sample == nil || rep.Sample.Trusted {
		t.Fatalf("expected Sample.Trusted == false, got %+v", rep.Sample)
	}
	foundGuard := false
	for _, p := range rep.Phases {
		if p.ID == "sample_checks" {
			if p.Status != StatusSkipped {
				t.Fatalf("sample_checks status = %s, want skipped", p.Status)
			}
			for _, c := range p.Checks {
				if c.Name == "sample_trust_guard" && c.Status == StatusSkipped {
					foundGuard = true
				}
			}
		}
	}
	if !foundGuard {
		t.Fatalf("missing sample_trust_guard skipped check in report: %+v", rep.Phases)
	}
	if _, err := os.Stat(filepath.Join(extSample, ".lake")); !os.IsNotExist(err) {
		t.Fatal("untrusted external sample must not be built (.lake exists)")
	}
	pinBytes, err := os.ReadFile(filepath.Join(extSample, "lean-toolchain"))
	if err != nil {
		t.Fatal(err)
	}
	if string(pinBytes) != "leanprover/lean4:v4.36.0\n" {
		t.Fatalf("external sample lean-toolchain modified to %q", pinBytes)
	}
}

func TestRunInputValidation(t *testing.T) {
	repo := repoRootForTest(t)
	badOpts := []struct {
		name string
		opts Options
	}{
		{"missing_both", Options{RepoRoot: repo}},
		{"missing_to", Options{RepoRoot: repo, From: "v4.36.0"}},
		{"bad_from", Options{RepoRoot: repo, From: "4.36.0", To: "v4.37.1"}},
		{"bad_to", Options{RepoRoot: repo, From: "v4.36.0", To: "nightly"}},
		{"bad_repo", Options{RepoRoot: t.TempDir(), From: "v4.36.0", To: "v4.37.1"}},
	}
	for _, tc := range badOpts {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := Run(context.Background(), tc.opts); err == nil {
				t.Fatalf("Run(%s) succeeded, want error", tc.name)
			}
		})
	}
}

func TestDeterministicSerialization(t *testing.T) {
	makeReport := func(reverse bool) *Report {
		checks := []Check{
			{Name: "b_check", Status: StatusExpectedChange, Summary: "delta", Details: []string{"z", "a", "a"}},
			{Name: "a_check", Status: StatusPassed, Summary: "ok", Details: []string{"2", "1"}},
		}
		skips := []string{"skip_b", "skip_a", "skip_a"}
		lims := []string{"lim_b", "lim_a"}
		if reverse {
			slices.Reverse(checks)
			slices.Reverse(checks[0].Details)
			slices.Reverse(checks[1].Details)
			slices.Reverse(skips)
			slices.Reverse(lims)
		}
		r := &Report{
			From: "v4.36.0",
			To:   "v4.37.1",
			Phases: []PhaseReport{
				{ID: "p1", Name: "Phase 1", Checks: checks, Notes: slices.Clone(skips)},
			},
			Skips:       skips,
			Limitations: lims,
		}
		FinalizeReport(r)
		return r
	}

	r1 := makeReport(false)
	r2 := makeReport(true)

	var j1, j2, t1, t2 bytes.Buffer
	if err := WriteJSON(&j1, r1); err != nil {
		t.Fatal(err)
	}
	if err := WriteJSON(&j2, r2); err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(j1.Bytes(), j2.Bytes()) {
		t.Fatalf("WriteJSON not deterministic:\n--- 1 ---\n%s\n--- 2 ---\n%s", j1.String(), j2.String())
	}

	if err := WriteText(&t1, r1); err != nil {
		t.Fatal(err)
	}
	if err := WriteText(&t2, r2); err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(t1.Bytes(), t2.Bytes()) {
		t.Fatalf("WriteText not deterministic:\n--- 1 ---\n%s\n--- 2 ---\n%s", t1.String(), t2.String())
	}
	if !strings.Contains(t1.String(), "schema="+Schema) || !strings.Contains(r1.FormatSummary(), "verdict=passed_with_expected_changes") {
		t.Fatalf("unexpected text/summary output:\n%s\n%s", t1.String(), r1.FormatSummary())
	}
}

// snapshotTreeHash captures every relative path and SHA-256 hash under root
// so end-to-end tests can assert the source tree is 100% unmodified.
func snapshotTreeHash(t *testing.T, root string) map[string]string {
	t.Helper()
	out := map[string]string{}
	err := filepath.WalkDir(root, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		rel, err := filepath.Rel(root, path)
		if err != nil {
			return err
		}
		if rel == "." {
			return nil
		}
		if d.IsDir() {
			out[rel+"/"] = "dir"
			return nil
		}
		data, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		sum := sha256.Sum256(data)
		out[rel] = hex.EncodeToString(sum[:])
		return nil
	})
	if err != nil {
		t.Fatalf("snapshot %s: %v", root, err)
	}
	return out
}

func assertTreeUnmodified(t *testing.T, label string, before, after map[string]string) {
	t.Helper()
	if len(before) != len(after) {
		t.Fatalf("%s file count changed: before=%d after=%d", label, len(before), len(after))
	}
	for k, v := range before {
		if after[k] != v {
			t.Fatalf("%s modified at %s (before=%s after=%s)", label, k, v, after[k])
		}
	}
}

func TestEndToEndRehearseV436ToV437(t *testing.T) {
	if os.Getenv("GOLEAN_TEST_REHEARSE") != "1" {
		t.Skip("set GOLEAN_TEST_REHEARSE=1 to run full local v4.36.0 -> v4.37.1 rehearsal")
	}

	repo := repoRootForTest(t)
	libgenDir := os.Getenv("GOLEAN_TEST_LIBGEN")
	if libgenDir == "" {
		t.Fatal("set GOLEAN_TEST_LIBGEN to a trusted libgen checkout")
	}

	helloBefore := snapshotTreeHash(t, filepath.Join(repo, "examples", "hello"))
	libleanBefore := snapshotTreeHash(t, filepath.Join(repo, "liblean"))
	pinBefore, err := os.ReadFile(filepath.Join(repo, "lean-toolchain"))
	if err != nil {
		t.Fatal(err)
	}

	rep, err := Run(context.Background(), Options{
		RepoRoot:         repo,
		From:             "v4.36.0",
		To:               "v4.37.1",
		LibgenDir:        libgenDir,
		SampleDir:        "examples/hello",
		SampleModules:    []string{"Hello"},
		IncludeCandidate: true,
	})
	if err != nil {
		t.Fatalf("Run(v4.36.0 -> v4.37.1): %v", err)
	}
	t.Logf("%s", rep.FormatSummary())

	// Verify overall verdict & status separation.
	if rep.Schema != Schema {
		t.Fatalf("schema = %q, want %q", rep.Schema, Schema)
	}
	if rep.Verdict != VerdictPassedWithExpectedChanges {
		var buf bytes.Buffer
		_ = WriteText(&buf, rep)
		t.Fatalf("verdict = %s, want %s\n%s", rep.Verdict, VerdictPassedWithExpectedChanges, buf.String())
	}
	if rep.Summary.Failed != 0 || rep.Summary.MissingPrerequisite != 0 {
		t.Fatalf("expected 0 failed and 0 missing_prerequisite, got %+v", rep.Summary)
	}
	if rep.Summary.Passed == 0 || rep.Summary.ExpectedChange == 0 {
		t.Fatalf("expected both passed and expected_change checks, got %+v", rep.Summary)
	}
	if rep.ExitCode(false) != 0 || rep.ExitCode(true) != 0 {
		t.Fatalf("expected exit code 0, got (%d, %d)", rep.ExitCode(false), rep.ExitCode(true))
	}

	// Phase 1: Profiles.
	if rep.Profiles == nil || rep.Profiles.From.Origin != OriginEmbedded || rep.Profiles.To.Origin != OriginEmbedded {
		t.Fatalf("unexpected profile origins: %+v", rep.Profiles)
	}
	if !rep.Profiles.From.RuntimeQualified || !rep.Profiles.To.RuntimeQualified {
		t.Fatalf("expected both runtimes qualified: from=%t to=%t", rep.Profiles.From.RuntimeQualified, rep.Profiles.To.RuntimeQualified)
	}
	if rep.Profiles.Diff == nil || !slices.Contains(rep.Profiles.Diff.RetireAdded, "lean_string_data") {
		t.Fatalf("expected lean_string_data in RetireAdded, got %+v", rep.Profiles.Diff)
	}

	// Phase 2: Surface ABI counts & checked-in reproducibility.
	if rep.Surface == nil || rep.Surface.Diff == nil {
		t.Fatalf("missing surface comparison: %+v", rep.Surface)
	}
	sd := rep.Surface.Diff
	if sd.FromCounts.Bound != 207 || sd.ToCounts.Bound != 213 {
		t.Fatalf("bound counts = %d -> %d, want 207 -> 213", sd.FromCounts.Bound, sd.ToCounts.Bound)
	}
	if sd.FromCounts.Skipped != 11 || sd.ToCounts.Skipped != 10 {
		t.Fatalf("skipped counts = %d -> %d, want 11 -> 10", sd.FromCounts.Skipped, sd.ToCounts.Skipped)
	}
	if sd.FromCounts.InlineTranslated != 591 || sd.ToCounts.InlineTranslated != 595 {
		t.Fatalf("inline translated = %d -> %d, want 591 -> 595", sd.FromCounts.InlineTranslated, sd.ToCounts.InlineTranslated)
	}
	if sd.FromCounts.InlineTotal != 599 || sd.ToCounts.InlineTotal != 604 {
		t.Fatalf("inline total = %d -> %d, want 599 -> 604", sd.FromCounts.InlineTotal, sd.ToCounts.InlineTotal)
	}
	if sd.FromCounts.InlineTested != 358 || sd.ToCounts.InlineTested != 361 {
		t.Fatalf("inline tested = %d -> %d, want 358 -> 361", sd.FromCounts.InlineTested, sd.ToCounts.InlineTested)
	}
	wantGained := []string{"lean_nat_hash", "lean_task_prio_of_nat", "lean_uint32_mix_hash"}
	if !slices.Equal(sd.InlineGained, wantGained) {
		t.Fatalf("InlineGained = %v, want %v", sd.InlineGained, wantGained)
	}
	if len(sd.InlineLost) != 0 || len(sd.InlineLostUnretired) != 0 {
		t.Fatalf("expected 0 lost inline comparisons, got lost=%v unretired=%v", sd.InlineLost, sd.InlineLostUnretired)
	}
	if !slices.Contains(sd.RetiredRemoved, "lean_string_data") {
		t.Fatalf("expected lean_string_data in RetiredRemoved, got %v", sd.RetiredRemoved)
	}
	if rep.Surface.To.MatchesCheckedIn == nil || !*rep.Surface.To.MatchesCheckedIn || len(rep.Surface.To.CheckedInDiffs) != 0 {
		t.Fatalf("v4.37.1 regenerated bindings did not match checked-in liblean/ byte-for-byte: %+v", rep.Surface.To)
	}

	// Phase 3: Native runtime & C comparisons.
	if rep.Native == nil || rep.Native.From == nil || rep.Native.To == nil {
		t.Fatalf("missing native results: %+v", rep.Native)
	}
	if rep.Native.From.Status != StatusPassed || rep.Native.From.Root.Passed != 10 || rep.Native.From.Liblean.Passed != 9 || rep.Native.From.Inline.Passed != 358 {
		t.Fatalf("unexpected v4.36.0 native counts: %+v", rep.Native.From)
	}
	if rep.Native.To.Status != StatusPassed || rep.Native.To.Root.Passed != 10 || rep.Native.To.Liblean.Passed != 9 || rep.Native.To.Inline.Passed != 361 {
		t.Fatalf("unexpected v4.37.1 native counts: %+v", rep.Native.To)
	}

	// Phase 4: Sample checks on copied examples/hello.
	if rep.Sample == nil || !rep.Sample.Trusted || rep.Sample.From == nil || rep.Sample.To == nil {
		t.Fatalf("missing sample comparison: %+v", rep.Sample)
	}
	if !rep.Sample.From.BuildPassed || !rep.Sample.To.BuildPassed {
		t.Fatalf("sample builds did not pass: from=%+v to=%+v", rep.Sample.From, rep.Sample.To)
	}
	if rep.Sample.From.DeclCount != 5 || rep.Sample.To.DeclCount != 5 {
		t.Fatalf("decl counts = %d -> %d, want 5 -> 5", rep.Sample.From.DeclCount, rep.Sample.To.DeclCount)
	}
	if rep.Sample.EnvDiff == nil || rep.Sample.EnvDiff.HasRegressions() {
		t.Fatalf("unexpected env diff regressions: %+v", rep.Sample.EnvDiff)
	}
	if rep.Sample.Compiler == nil || rep.Sample.Compiler.HasChanges() {
		t.Fatalf("unexpected compiler export/layout drift: %+v", rep.Sample.Compiler)
	}
	if rep.Sample.Leanvet == nil || rep.Sample.Leanvet.HasRegression || rep.Sample.Leanvet.From.Total != 0 || rep.Sample.Leanvet.To.Total != 0 {
		t.Fatalf("unexpected leanvet delta: %+v", rep.Sample.Leanvet)
	}

	// Phase 5: Declaration diff (leandiff).
	if rep.DeclDiff == nil {
		t.Fatal("missing DeclDiff")
	}
	if rep.DeclDiff.Status != StatusExpectedChange {
		t.Fatalf("DeclDiff.Status = %s, want expected_change", rep.DeclDiff.Status)
	}
	if len(rep.DeclDiff.Regressions) != 0 {
		t.Fatalf("expected 0 declDiff regressions, got %+v", rep.DeclDiff.Regressions)
	}
	if len(rep.DeclDiff.IncompleteCoverage) != 0 {
		t.Fatalf("expected 0 declDiff incomplete coverage gaps, got %+v", rep.DeclDiff.IncompleteCoverage)
	}
	if len(rep.DeclDiff.ExcludedStdlibCoverage) == 0 || len(rep.DeclDiff.StdlibOrigins) == 0 || len(rep.Disclosures) == 0 {
		t.Fatalf("expected verified stdlib origin disclosures, got excluded=%d origins=%d disclosures=%v",
			len(rep.DeclDiff.ExcludedStdlibCoverage), len(rep.DeclDiff.StdlibOrigins), rep.Disclosures)
	}
	if len(rep.DeclDiff.StdlibExternChurn) != 2 {
		t.Fatalf("expected 2 stdlib externDeps churn decls (Hello.add_zero, Hello.even), got %+v", rep.DeclDiff.StdlibExternChurn)
	}

	// Serialization sanity check.
	var jsonBuf, textBuf bytes.Buffer
	if err := WriteJSON(&jsonBuf, rep); err != nil {
		t.Fatalf("WriteJSON: %v", err)
	}
	if err := WriteText(&textBuf, rep); err != nil {
		t.Fatalf("WriteText: %v", err)
	}
	var roundTrip Report
	if err := json.Unmarshal(jsonBuf.Bytes(), &roundTrip); err != nil {
		t.Fatalf("round-trip unmarshal JSON: %v", err)
	}
	if roundTrip.Verdict != rep.Verdict || roundTrip.Summary != rep.Summary {
		t.Fatalf("round-trip mismatch: %+v vs %+v", roundTrip.Summary, rep.Summary)
	}

	// Verify examples/hello, liblean/, and lean-toolchain are 100% unmodified.
	assertTreeUnmodified(t, "examples/hello", helloBefore, snapshotTreeHash(t, filepath.Join(repo, "examples", "hello")))
	assertTreeUnmodified(t, "liblean", libleanBefore, snapshotTreeHash(t, filepath.Join(repo, "liblean")))
	pinAfter, err := os.ReadFile(filepath.Join(repo, "lean-toolchain"))
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(pinBefore, pinAfter) {
		t.Fatalf("lean-toolchain modified: before=%q after=%q", pinBefore, pinAfter)
	}
}

func TestEndToEndUnembeddedCandidate(t *testing.T) {
	if os.Getenv("GOLEAN_TEST_REHEARSE") != "1" {
		t.Skip("set GOLEAN_TEST_REHEARSE=1 to run local unembedded candidate rehearsal")
	}

	repo := repoRootForTest(t)
	helloBefore := snapshotTreeHash(t, filepath.Join(repo, "examples", "hello"))

	rep, err := Run(context.Background(), Options{
		RepoRoot:         repo,
		From:             "v4.34.0",
		To:               "v4.34.1",
		SkipNative:       true,
		SampleDir:        "examples/hello",
		SampleModules:    []string{"Hello"},
		IncludeCandidate: true,
	})
	if err != nil {
		t.Fatalf("Run(v4.34.0 -> v4.34.1): %v", err)
	}
	t.Logf("%s", rep.FormatSummary())

	if rep.Summary.Failed != 0 {
		var buf bytes.Buffer
		_ = WriteText(&buf, rep)
		t.Fatalf("expected 0 failed checks on unembedded candidate rehearsal:\n%s", buf.String())
	}
	if rep.Profiles == nil {
		t.Fatal("missing profiles")
	}
	if rep.Profiles.From.Origin != OriginEmbeddedSubprocess {
		t.Fatalf("v4.34.0 origin = %s, want %s", rep.Profiles.From.Origin, OriginEmbeddedSubprocess)
	}
	if rep.Profiles.To.Origin != OriginCandidateUnembedded {
		t.Fatalf("v4.34.1 origin = %s, want %s", rep.Profiles.To.Origin, OriginCandidateUnembedded)
	}
	if rep.Profiles.To.RuntimeQualified {
		t.Fatal("expected unembedded candidate v4.34.1 runtime not to be qualified")
	}
	if !slices.Contains(rep.Profiles.LocalCandidates, "v4.34.1") {
		t.Fatalf("expected v4.34.1 in LocalCandidates, got %v", rep.Profiles.LocalCandidates)
	}
	if rep.Sample == nil || rep.Sample.From == nil || rep.Sample.To == nil || !rep.Sample.From.BuildPassed || !rep.Sample.To.BuildPassed {
		t.Fatalf("expected sample builds to pass for v4.34.0 and v4.34.1: %+v", rep.Sample)
	}
	if rep.Sample.Leanvet == nil || rep.Sample.Leanvet.HasRegression {
		t.Fatalf("unexpected leanvet regression on unembedded candidate: %+v", rep.Sample.Leanvet)
	}
	if rep.DeclDiff == nil || len(rep.DeclDiff.Regressions) != 0 {
		t.Fatalf("unexpected leandiff regressions on v4.34.0 -> v4.34.1: %+v", rep.DeclDiff)
	}

	assertTreeUnmodified(t, "examples/hello", helloBefore, snapshotTreeHash(t, filepath.Join(repo, "examples", "hello")))
}
