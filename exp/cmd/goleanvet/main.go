// Command goleanvet checks the Go-to-Lean verification boundary (wire parity,
// dead UNKNOWN channels, dropped parsed IR fields, and bridge islands), and
// optionally composes with leanvet for Lean-side hygiene.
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
	"github.com/tmc/golean/exp/internal/goleanvet"
	"github.com/tmc/golean/exp/internal/vet"
)

func main() {
	os.Exit(run(context.Background(), os.Args[1:], os.Stdout, os.Stderr))
}

func run(ctx context.Context, args []string, stdout, stderr io.Writer) int {
	fs := flag.NewFlagSet("goleanvet", flag.ContinueOnError)
	fs.SetOutput(stderr)

	manifestPath := fs.String("manifest", "", "path to goleanvet JSON bridge manifest")
	leanRoot := fs.String("lean", "", "Lean 4 Lake workspace root directory")
	goDirs := fs.String("go", "", "comma-separated Go bridge/extractor package directories")
	bridges := fs.String("bridge", "", "optional comma-separated explicit Lean @[export] bridge .lean files")
	subsystems := fs.String("subsystems", "", "optional comma-separated Lean subdirectories to check for Go bridge reachability")
	trackedFields := fs.String("track-fields", "", "optional comma-separated domain IR struct fields to check for write-only drops")
	mods := fs.String("mod", "", "comma-separated compiled Lean modules to inspect when -fast is false")
	exclude := fs.String("exclude-mod", "", "modules intentionally excluded from compiled inspection")
	fast := fs.Bool("fast", false, "source/AST preview without compiled inspection")
	noLeanVet := fs.Bool("no-leanvet", false, "skip Lean-only leanvet checks")
	jsonOut := fs.Bool("json", false, "emit structured JSON report")
	strict := fs.Bool("strict", false, "exit 1 on WARNING or higher (default: ERROR or higher)")
	allowCompiler := fs.Bool("allow-compiler", false, "allow compiler-trusted axioms (Lean.ofReduceBool, Lean.trustCompiler)")

	fs.Usage = func() {
		fmt.Fprintln(stderr, "usage: goleanvet [-manifest file.json] [-lean dir] [-go dir1,dir2] [-mod ModA | -fast] [-no-leanvet] [-json] [-strict]")
		fs.PrintDefaults()
	}

	if err := fs.Parse(args); err != nil {
		if err == flag.ErrHelp {
			return 0
		}
		return 2
	}

	var manifest *goleanvet.Manifest
	if *manifestPath != "" {
		var err error
		manifest, err = goleanvet.LoadManifest(*manifestPath)
		if err != nil {
			fmt.Fprintf(stderr, "goleanvet: %v\n", err)
			return 2
		}
	}

	dirs := splitCSV(*goDirs)
	dirs = append(dirs, fs.Args()...)
	if len(dirs) == 0 && *leanRoot == "" && manifest == nil {
		fs.Usage()
		return 2
	}

	if *mods != "" && (len(splitCSV(*mods)) == 0 || *fast || *noLeanVet || (*leanRoot == "" && (manifest == nil || manifest.LeanRoot == ""))) {
		fmt.Fprintln(stderr, "-mod requires a Lean workspace and enabled environment inspection")
		return 2
	}
	if *exclude != "" && len(splitCSV(*exclude)) == 0 {
		fmt.Fprintln(stderr, "empty -exclude-mod")
		return 2
	}
	var policy *axioms.AxiomPolicy
	if *allowCompiler {
		if *fast || *noLeanVet || (*leanRoot == "" && (manifest == nil || manifest.LeanRoot == "")) {
			fmt.Fprintln(stderr, "-allow-compiler requires compiled inspection")
			return 2
		}
		core := axioms.CoreAxiomPolicy()
		policy = &core
		policy.AllowCompiler = true
	}

	rep, err := goleanvet.Run(ctx, goleanvet.Options{
		LeanRoot:       *leanRoot,
		GoDirs:         dirs,
		BridgeFiles:    splitCSV(*bridges),
		Manifest:       manifest,
		TrackedFields:  splitCSV(*trackedFields),
		Subsystems:     splitCSV(*subsystems),
		Fast:           *fast,
		RunLeanVet:     !*noLeanVet && (*leanRoot != "" || (manifest != nil && manifest.LeanRoot != "")),
		LeanModules:    splitCSV(*mods),
		ExcludeModules: splitCSV(*exclude),
		Policy:         policy,
	})
	if err != nil {
		fmt.Fprintf(stderr, "goleanvet: %v\n", err)
		return 2
	}

	if *jsonOut {
		enc := json.NewEncoder(stdout)
		enc.SetIndent("", "  ")
		if err := enc.Encode(rep); err != nil {
			fmt.Fprintf(stderr, "goleanvet: encode json: %v\n", err)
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
