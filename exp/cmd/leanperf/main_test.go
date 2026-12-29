package main

import (
	"bytes"
	"strings"
	"testing"

	"github.com/tmc/golean/exp/internal/leanperf"
)

func TestReport(t *testing.T) {
	minor := leanperf.Finding{Line: 3, Check: "box", Func: "f", Loop: true, Detail: "d"}
	likely := leanperf.Finding{Line: 4, Check: "copy", Func: "g", Loop: true, Detail: "d"}
	tests := []struct {
		name       string
		findings   []leanperf.Finding
		incomplete []string
		all        bool
		code       int
		text, json string // substrings of the output
	}{
		{"clean", nil, []string{}, false, 0, "", `{"checked":2,"findings":[],"incomplete":[]}`},
		{"minor", []leanperf.Finding{minor}, []string{}, false, 0, "", `"findings":[]`},
		{"minor with -all", []leanperf.Finding{minor}, []string{}, true, 1, "3: box: f: d\n", `"func":"f"`},
		{"likely", []leanperf.Finding{likely}, []string{}, false, 1, "4: copy: g: d\n", `"func":"g"`},
		{"incomplete only", nil, []string{"h"}, false, 1, "incomplete: h has too many paths to check\n", `"findings":[],"incomplete":["h"]}`},
	}
	for _, tt := range tests {
		for _, json := range []bool{false, true} {
			name, want := tt.name+"/text", tt.text
			if json {
				name, want = tt.name+"/json", tt.json
			}
			t.Run(name, func(t *testing.T) {
				var stdout, stderr bytes.Buffer
				r := &leanperf.Report{Checked: 2, Findings: tt.findings, Incomplete: tt.incomplete}
				if code := report(r, tt.all, json, &stdout, &stderr); code != tt.code {
					t.Errorf("exit code = %d, want %d", code, tt.code)
				}
				if got := stdout.String(); !strings.Contains(got, want) || want == "" && got != "" {
					t.Errorf("output = %q, want %q", got, want)
				}
				if got, want := stderr.String(), "leanperf: checked 2 functions\n"; got != want {
					t.Errorf("stderr = %q, want %q", got, want)
				}
			})
		}
	}
}
