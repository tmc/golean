// Command leanperf reports hidden costs in built Lean modules.
//
// Usage:
//
//	leanperf [-all] [-json] dir module...
//
// By default it reports updates that copy in loops, and reference counts
// that tasks update in loops. With -all it also reports boxed numbers,
// closure calls, other parameters that could be borrowed and code outside
// loops. Findings are hints, not measurements.
//
// Exit codes:
//   - 0: no findings.
//   - 1: at least one finding, or a function that could not be checked.
//   - 2: usage or inspection error.
package main

import (
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"

	"github.com/tmc/golean/exp/internal/leanperf"
)

func main() {
	os.Exit(run(context.Background(), os.Args[1:], os.Stdout, os.Stderr))
}

func run(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("leanperf", flag.ContinueOnError)
	fs.SetOutput(stderr)
	all := fs.Bool("all", false, "report every finding, including minor ones")
	jsonOut := fs.Bool("json", false, "print the report as JSON")
	fs.Usage = func() {
		fmt.Fprintln(stderr, "usage: leanperf [-all] [-json] dir module...")
		fs.PrintDefaults()
	}
	if err := fs.Parse(args); err != nil {
		if err == flag.ErrHelp {
			return 0
		}
		return 2
	}
	if fs.NArg() < 2 {
		fs.Usage()
		return 2
	}
	r, err := leanperf.Inspect(ctx, fs.Arg(0), fs.Args()[1:]...)
	if err != nil {
		fmt.Fprintf(stderr, "leanperf: %v\n", err)
		return 2
	}
	return report(r, *all, *jsonOut, stdout, stderr)
}

// report prints r and returns the exit code.
func report(r *leanperf.Report, all, jsonOut bool, stdout, stderr io.Writer) int {
	fmt.Fprintf(stderr, "leanperf: checked %d functions\n", r.Checked)
	shown := []leanperf.Finding{}
	for _, f := range r.Findings {
		if all || f.Likely() {
			shown = append(shown, f)
		}
	}
	r.Findings = shown
	if jsonOut {
		if err := json.NewEncoder(stdout).Encode(r); err != nil {
			fmt.Fprintf(stderr, "leanperf: %v\n", err)
			return 2
		}
	} else {
		for _, f := range r.Findings {
			fmt.Fprintf(stdout, "%d: %s: %s: %s\n", f.Line, f.Check, f.Func, f.Detail)
		}
		for _, n := range r.Incomplete {
			fmt.Fprintf(stdout, "incomplete: %s has too many paths to check\n", n)
		}
	}
	if len(r.Findings)+len(r.Incomplete) > 0 {
		return 1
	}
	return 0
}
