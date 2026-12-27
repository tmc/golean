// Command leandiff compares Lean 4 declaration snapshots and captures
// body-enriched snapshots from built Lean 4 projects.
//
// Usage:
//
//	leandiff [-json] [-strict] <before-snapshot> <after-snapshot>
//	leandiff snapshot [-o <file>] <project-dir> <module>...
//
// Exit codes:
//   - 0: comparison succeeded with no semantic, structural, or trust findings
//     (and complete coverage when -strict is set), or snapshot capture succeeded.
//   - 1: comparison found at least one semantic, structural, or trust finding
//     (added, removed, kind_changed, structural_type_change,
//     changed_definition_behind_theorem, definition_body_change,
//     proof_body_change, axiom_added, axiom_removed, trust_flag_change), or in
//     -strict mode also alpha_metadata_type_change, unknown_coverage, or
//     incomplete coverage.
//   - 2: usage, flag, I/O, parse, or Lean inspection error.
package main

import (
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"

	"github.com/tmc/golean/exp/internal/leandiff"
)

func main() {
	os.Exit(run(context.Background(), os.Args[1:], os.Stdout, os.Stderr))
}

func run(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	if len(args) > 0 && args[0] == "snapshot" {
		return runSnapshot(ctx, args[1:], stdout, stderr)
	}
	return runCompare(args, stdout, stderr)
}

func runCompare(args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("leandiff", flag.ContinueOnError)
	fs.SetOutput(stderr)

	jsonOut := fs.Bool("json", false, "emit structured JSON report (golean.leandiff/v1)")
	strict := fs.Bool("strict", false, "exit 1 on incomplete coverage, unknown_coverage, or alpha/metadata type changes in addition to semantic/trust findings")

	fs.Usage = func() {
		fmt.Fprintln(stderr, "usage:")
		fmt.Fprintln(stderr, "  leandiff [-json] [-strict] <before-snapshot> <after-snapshot>")
		fmt.Fprintln(stderr, "  leandiff snapshot [-o <file>] <project-dir> <module>...")
		fmt.Fprintln(stderr, "")
		fmt.Fprintln(stderr, "exit codes:")
		fmt.Fprintln(stderr, "  0  no semantic/structural/trust findings (and complete coverage under -strict)")
		fmt.Fprintln(stderr, "  1  semantic/structural/trust findings (or incomplete/alpha/unknown under -strict)")
		fmt.Fprintln(stderr, "  2  usage, I/O, parse, or inspection error")
		fmt.Fprintln(stderr, "")
		fs.PrintDefaults()
	}

	if err := fs.Parse(args); err != nil {
		if err == flag.ErrHelp {
			return 0
		}
		return 2
	}
	if fs.NArg() != 2 {
		fmt.Fprintln(stderr, "leandiff: expected <before-snapshot> <after-snapshot>")
		fs.Usage()
		return 2
	}

	before, err := leandiff.LoadFile(fs.Arg(0))
	if err != nil {
		fmt.Fprintf(stderr, "leandiff: %v\n", err)
		return 2
	}
	after, err := leandiff.LoadFile(fs.Arg(1))
	if err != nil {
		fmt.Fprintf(stderr, "leandiff: %v\n", err)
		return 2
	}
	rep, err := leandiff.Compare(before, after)
	if err != nil {
		fmt.Fprintf(stderr, "leandiff: %v\n", err)
		return 2
	}

	if *jsonOut {
		if err := leandiff.WriteJSON(stdout, rep); err != nil {
			fmt.Fprintf(stderr, "leandiff: %v\n", err)
			return 2
		}
	} else {
		if err := leandiff.WriteText(stdout, rep); err != nil {
			fmt.Fprintf(stderr, "leandiff: %v\n", err)
			return 2
		}
		fmt.Fprintln(stderr, rep.FormatSummary())
	}

	if *strict {
		if rep.HasStrictFindings() {
			return 1
		}
		return 0
	}
	if rep.HasFindings() {
		return 1
	}
	return 0
}

func runSnapshot(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("leandiff snapshot", flag.ContinueOnError)
	fs.SetOutput(stderr)

	outPath := fs.String("o", "", "output file path (default: stdout)")
	fs.Usage = func() {
		fmt.Fprintln(stderr, "usage: leandiff snapshot [-o <file>] <project-dir> <module>...")
		fs.PrintDefaults()
	}

	if err := fs.Parse(args); err != nil {
		if err == flag.ErrHelp {
			return 0
		}
		return 2
	}
	if fs.NArg() < 2 {
		fmt.Fprintln(stderr, "leandiff snapshot: expected <project-dir> <module>...")
		fs.Usage()
		return 2
	}

	snap, err := leandiff.Capture(ctx, fs.Arg(0), fs.Args()[1:])
	if err != nil {
		fmt.Fprintf(stderr, "leandiff snapshot: %v\n", err)
		return 2
	}

	var dst io.Writer = stdout
	var outFile *os.File
	if *outPath != "" {
		f, err := os.Create(*outPath)
		if err != nil {
			fmt.Fprintf(stderr, "leandiff snapshot: create %s: %v\n", *outPath, err)
			return 2
		}
		outFile = f
		dst = f
	}

	enc := json.NewEncoder(dst)
	enc.SetIndent("", "  ")
	if err := enc.Encode(snap); err != nil {
		if outFile != nil {
			_ = outFile.Close()
		}
		fmt.Fprintf(stderr, "leandiff snapshot: encode json: %v\n", err)
		return 2
	}
	if outFile != nil {
		if err := outFile.Close(); err != nil {
			fmt.Fprintf(stderr, "leandiff snapshot: close %s: %v\n", *outPath, err)
			return 2
		}
	}
	return 0
}
