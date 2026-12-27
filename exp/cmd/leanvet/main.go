// Command leanvet runs Lean-only static and environment-backed verification
// hygiene checks on a Lean 4 Lake workspace.
package main

import (
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"strings"

	"github.com/tmc/golean/exp/internal/axioms"
	"github.com/tmc/golean/exp/internal/leanvet"
	"github.com/tmc/golean/exp/internal/vet"
)

func main() {
	os.Exit(run(context.Background(), os.Args[1:], os.Stdout, os.Stderr))
}

func run(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("leanvet", flag.ContinueOnError)
	fs.SetOutput(stderr)

	root := fs.String("root", ".", "Lean 4 Lake workspace root directory")
	mods := fs.String("mod", "", "comma-separated compiled Lean modules to inspect via golean/environment")
	noBuild := fs.Bool("no-build", false, "check existing module timestamps instead of rebuilding")
	exclude := fs.String("exclude-mod", "", "modules intentionally excluded from compiled inspection")
	fast := fs.Bool("fast", false, "source-only fast mode (skip .olean environment inspection)")
	jsonOut := fs.Bool("json", false, "emit structured JSON report")
	strict := fs.Bool("strict", false, "exit 1 on WARNING or higher (default: ERROR or higher)")
	allowCompiler := fs.Bool("allow-compiler", false, "allow compiler-trusted axioms (Lean.ofReduceBool, Lean.trustCompiler)")

	fs.Usage = func() {
		fmt.Fprintln(stderr, "usage: leanvet [-root dir] [-mod ModA,ModB] [-fast] [-json] [-strict] [-allow-compiler]")
		fs.PrintDefaults()
	}

	if err := fs.Parse(args); err != nil {
		if err == flag.ErrHelp {
			return 0
		}
		return 2
	}
	if fs.NArg() == 1 && *root == "." {
		*root = fs.Arg(0)
	} else if fs.NArg() > 0 {
		fmt.Fprintln(stderr, "leanvet: expected at most one positional workspace directory")
		return 2
	}

	if *mods != "" && (len(splitCSV(*mods)) == 0 || *fast) {
		fmt.Fprintln(stderr, "-mod requires a Lean workspace and enabled environment inspection")
		return 2
	}
	if *exclude != "" && len(splitCSV(*exclude)) == 0 {
		fmt.Fprintln(stderr, "empty -exclude-mod")
		return 2
	}
	var policy *axioms.AxiomPolicy
	if *allowCompiler {
		if *fast {
			fmt.Fprintln(stderr, "-allow-compiler requires compiled inspection")
			return 2
		}
		core := axioms.CoreAxiomPolicy()
		policy = &core
		policy.AllowCompiler = true
	}

	rep, err := leanvet.Run(ctx, leanvet.Options{
		Root: *root, NoBuild: *noBuild, ExcludeModules: splitCSV(*exclude),
		Modules: splitCSV(*mods),
		Policy:  policy,
		Fast:    *fast,
	})
	if err != nil {
		fmt.Fprintf(stderr, "leanvet: %v\n", err)
		return 2
	}

	if *jsonOut {
		enc := json.NewEncoder(stdout)
		enc.SetIndent("", "  ")
		if err := enc.Encode(rep); err != nil {
			fmt.Fprintf(stderr, "leanvet: encode json: %v\n", err)
			return 2
		}
	} else {
		for _, d := range rep.Diagnostics {
			fmt.Fprintln(stdout, d.Format())
		}
		fmt.Fprintln(stderr, rep.FormatSummary())
	}

	failMin := vet.SeverityError
	if *strict {
		failMin = vet.SeverityWarning
	}
	if rep.Mode == "full" && !rep.Coverage.Complete {
		return 2
	}
	if rep.HasAtLeast(failMin) {
		return 1
	}
	return 0
}

func splitCSV(s string) []string {
	if strings.TrimSpace(s) == "" {
		return nil
	}
	var out []string
	for _, p := range strings.Split(s, ",") {
		if t := strings.TrimSpace(p); t != "" {
			out = append(out, t)
		}
	}
	return out
}
