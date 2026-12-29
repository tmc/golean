package leanperf

import (
	"context"
	"fmt"
	"os"
	"slices"
	"testing"

	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

// want lists what testdata/Perf.lean should report. Each function has a
// counterpart without the cost, which must not appear.
var want = []string{
	"copy copyPush likely",
	"borrow getOwned likely",
	"borrow ownedLoop likely",
	"closure closureLoop",
	"box boxLoop",
}

func summary(fs []Finding) []string {
	var out []string
	for _, f := range fs {
		s := f.Check + " " + f.Func
		if f.Likely() {
			s += " likely"
		}
		out = append(out, s)
	}
	return out
}

// TestCheck reads IR saved from testdata/Perf.lean with Lean 4.37.1.
func TestCheck(t *testing.T) {
	f, err := os.Open("testdata/perf.jsonl")
	if err != nil {
		t.Fatal(err)
	}
	defer f.Close()
	p, err := read(f)
	if err != nil {
		t.Fatal(err)
	}
	fs, incomplete := check(p)
	if got := summary(fs); !slices.Equal(got, want) {
		t.Errorf("findings:\n got %q\nwant %q", got, want)
	}
	if len(incomplete) > 0 {
		t.Errorf("incomplete: %q", incomplete)
	}
	const detail = "Array.push updates field 1 of a, which is used again later: this copies it"
	if fs[0].Detail != detail {
		t.Errorf("detail = %q, want %q", fs[0].Detail, detail)
	}
}

func TestInspect(t *testing.T) {
	release := os.Getenv("GOLEAN_TEST_RELEASE")
	if release == "" {
		t.Skip("set GOLEAN_TEST_RELEASE")
	}
	ctx := context.Background()
	dir := t.TempDir()
	if err := os.CopyFS(dir, os.DirFS("testdata")); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(dir+"/lean-toolchain", fmt.Appendf(nil, "leanprover/lean4:%s\n", release), 0o666); err != nil {
		t.Fatal(err)
	}
	tc, err := toolchain.Subprocess(ctx, dir)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := lake.Build(ctx, tc, dir, lake.BuildOptions{}, "Perf"); err != nil {
		t.Fatal(err)
	}
	r, err := Inspect(ctx, dir, "Perf")
	if err != nil {
		t.Fatal(err)
	}
	if got := summary(r.Findings); !slices.Equal(got, want) {
		t.Errorf("findings:\n got %q\nwant %q", got, want)
	}
	if _, err := Inspect(ctx, dir, "Missing"); err == nil {
		t.Error("Inspect of a missing module succeeded")
	}
}
