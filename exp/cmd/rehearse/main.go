// Command rehearse runs a dry-run Lean 4 upgrade rehearsal across GoLean's
// five verification phases without modifying repository pins, fetching
// toolchains, or mutating sample source trees.
//
// Usage:
//
//	rehearse -from v4.36.0 -to v4.37.1 [-libgen /path/to/libgen] [flags]
//
//	rehearse -projects projects.json -trust-sample -to v4.37.1 [-libgen /path/to/libgen]
//
// Exit codes:
//   - 0: no failed checks, no incomplete-coverage checks, and no missing
//     prerequisites (allows passed, expected_change, and skipped checks).
//   - 1: one or more failed checks (or any incomplete or missing_prerequisite
//     check under -strict).
//   - 2: usage, flag, or setup error, or incomplete / missing_prerequisite when
//     -strict is not set (distinguishing absent prerequisites or incomplete
//     coverage from regressions).
package main

import (
	"context"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"

	"github.com/tmc/golean/exp/internal/rehearse"
)

func main() {
	os.Exit(run(context.Background(), os.Args[1:], os.Stdout, os.Stderr))
}

type moduleListFlag []string

func (m *moduleListFlag) String() string {
	return strings.Join(*m, ",")
}

func (m *moduleListFlag) Set(value string) error {
	var added int
	for _, part := range strings.Split(value, ",") {
		if trimmed := strings.TrimSpace(part); trimmed != "" {
			*m = append(*m, trimmed)
			added++
		}
	}
	if added == 0 {
		return fmt.Errorf("empty module name")
	}
	return nil
}

func run(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	return runWith(ctx, args, stdout, stderr, rehearse.Run)
}

func runWith(ctx context.Context, args []string, stdout, stderr io.Writer, execute func(context.Context, rehearse.Options) (*rehearse.Report, error)) int {
	fs := flag.NewFlagSet("rehearse", flag.ContinueOnError)
	fs.SetOutput(stderr)

	var opts rehearse.Options
	var mods moduleListFlag
	projects := fs.String("projects", "", "JSON project list (requires -trust-sample and -to, reads each lean-toolchain)")
	fs.StringVar(&opts.From, "from", "", "source Lean 4 release label (e.g. v4.36.0)")
	fs.StringVar(&opts.To, "to", "", "target Lean 4 release label (e.g. v4.37.1)")
	fs.StringVar(&opts.FromProfilePath, "from-profile", "", "optional explicit candidate profile JSON for -from")
	fs.StringVar(&opts.ToProfilePath, "to-profile", "", "optional explicit candidate profile JSON for -to")
	fs.StringVar(&opts.LibgenDir, "libgen", "", "explicit path to a trusted libgen checkout (never auto-guessed)")
	fs.StringVar(&opts.RepoRoot, "repo", ".", "GoLean repository root directory (read-only)")
	fs.StringVar(&opts.SampleDir, "sample", "", "local Lean sample project directory (default: examples/hello under -repo)")
	fs.Var(&mods, "mod", "Lean module(s) to inspect in -sample (repeatable or comma-separated)")
	fs.BoolVar(&opts.TrustSample, "trust-sample", false, "allow lake build and Lean inspection on an external -sample directory")
	fs.BoolVar(&opts.SkipNative, "skip-native", false, "skip Phase 3 native runtime and C comparison tests")
	fs.BoolVar(&opts.SkipSample, "skip-sample", false, "skip Phases 4-5 sample checks and leandiff comparison")
	fs.BoolVar(&opts.IncludeCandidate, "include-candidate", false, "list installed unembedded local elan candidates (never fetches)")
	jsonOut := fs.Bool("json", false, "emit structured JSON report")
	strict := fs.Bool("strict", false, "exit 1 on incomplete coverage or missing_prerequisite in addition to failed checks")

	fs.Usage = func() {
		fmt.Fprintln(stderr, "usage: rehearse -projects projects.json -trust-sample -to <v4.x.y> [flags]")
		fmt.Fprintln(stderr, "usage: rehearse -from <v4.x.y> -to <v4.x.y> [flags]")
		fmt.Fprintln(stderr, "")
		fmt.Fprintln(stderr, "exit codes:")
		fmt.Fprintln(stderr, "  0  passed / passed_with_expected_changes (no failed, incomplete, or missing_prerequisite checks)")
		fmt.Fprintln(stderr, "  1  one or more failed checks (or incomplete / missing_prerequisite under -strict)")
		fmt.Fprintln(stderr, "  2  usage/flag/setup error, or incomplete / missing_prerequisite when not -strict")
		fmt.Fprintln(stderr, "")
		fs.PrintDefaults()
	}

	if err := fs.Parse(args); err != nil {
		if err == flag.ErrHelp {
			return 0
		}
		return 2
	}
	if fs.NArg() > 0 {
		fmt.Fprintf(stderr, "rehearse: unexpected positional arguments: %s\n", strings.Join(fs.Args(), " "))
		fs.Usage()
		return 2
	}
	opts.SampleModules = mods
	if *projects != "" {
		return runProjects(ctx, *projects, opts, *strict, *jsonOut, stdout, stderr, execute)
	}

	rep, err := execute(ctx, opts)
	if err != nil {
		fmt.Fprintf(stderr, "rehearse: %v\n", err)
		return 2
	}

	if *jsonOut {
		if err := rehearse.WriteJSON(stdout, rep); err != nil {
			fmt.Fprintf(stderr, "rehearse: %v\n", err)
			return 2
		}
	} else {
		if err := rehearse.WriteText(stdout, rep); err != nil {
			fmt.Fprintf(stderr, "rehearse: %v\n", err)
			return 2
		}
		fmt.Fprintln(stderr, rep.FormatSummary())
	}

	return rep.ExitCode(*strict)
}
