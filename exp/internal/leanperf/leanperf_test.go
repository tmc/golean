package leanperf

import (
	"context"
	"fmt"
	"os"
	"slices"
	"strings"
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
	"copy tryLoop likely",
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
	r := check(p)
	if got := summary(r.Findings); !slices.Equal(got, want) {
		t.Errorf("findings:\n got %q\nwant %q", got, want)
	}
	if len(r.Incomplete) > 0 {
		t.Errorf("incomplete: %q", r.Incomplete)
	}
	const detail = "Array.push updates field 1 of a, which is used again later: this copies it; only its size is used, so read that first"
	if got := r.Findings[0].Detail; got != detail {
		t.Errorf("detail = %q, want %q", got, detail)
	}
}

func TestRead(t *testing.T) {
	const decl = `{"name":"f","params":[],"own":true}` + "\n"
	const end = `{"lines":{}}` + "\n"
	tests := []struct {
		name, in string
		err      string // empty if the input is valid
	}{
		{"empty module", end, ""},
		{"declaration", decl + end, ""},
		{"no output", "", "missing final record"},
		{"cut after a record", decl, "missing final record"},
		{"cut within a record", decl[:12], "unexpected end of JSON input"},
		{"two final records", end + end, "data after final record"},
		{"declaration after end", end + decl, "data after final record"},
		{"duplicate declaration", decl + decl + end, "duplicate declaration f"},
		{"no name", "{}\n" + end, "declaration without a name"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			_, err := read(strings.NewReader(tt.in))
			if tt.err == "" {
				if err != nil {
					t.Fatal(err)
				}
				return
			}
			if err == nil || !strings.Contains(err.Error(), tt.err) {
				t.Errorf("error = %v, want %q", err, tt.err)
			}
		})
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
