package goleanvet

import (
	"context"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"github.com/tmc/golean/exp/internal/axioms"
	"github.com/tmc/golean/exp/internal/leanvet"
	"github.com/tmc/golean/exp/internal/vet"
)

// BridgeContract declares one Go-to-Lean bridge's expected exported symbols,
// wire subkinds, and accepted/rejected verdicts. When supplied via [Manifest],
// goleanvet fails if discovery finds an @[export] omitted from the manifest.
type BridgeContract struct {
	LeanFile     string   `json:"lean_file"`
	Exports      []string `json:"exports,omitempty"`
	WireTags     []string `json:"wire_tags,omitempty"`
	WireSubkinds []string `json:"wire_subkinds,omitempty"`
	Verdicts     []string `json:"verdicts,omitempty"`
}

// Manifest declares project-specific Go-to-Lean bridge contracts and optional
// domain-specific IR fields or Lean subsystems to verify. Keeping domain names
// in the manifest keeps goleanvet itself domain-neutral.
type Manifest struct {
	LeanRoot      string           `json:"lean_root,omitempty"`
	GoDirs        []string         `json:"go_dirs,omitempty"`
	Bridges       []BridgeContract `json:"bridges,omitempty"`
	Subsystems    []string         `json:"subsystems,omitempty"`
	TrackedFields []string         `json:"tracked_fields,omitempty"`
}

// LoadManifest reads a JSON [Manifest] from path and resolves relative paths
// against the manifest's parent directory.
func LoadManifest(path string) (*Manifest, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("goleanvet: read manifest %s: %w", path, err)
	}
	var m Manifest
	if err := json.Unmarshal(data, &m); err != nil {
		return nil, fmt.Errorf("goleanvet: parse manifest %s: %w", path, err)
	}
	base := filepath.Dir(path)
	if m.LeanRoot != "" && !filepath.IsAbs(m.LeanRoot) {
		m.LeanRoot = filepath.Join(base, m.LeanRoot)
	}
	for i, d := range m.GoDirs {
		if d != "" && !filepath.IsAbs(d) {
			m.GoDirs[i] = filepath.Join(base, d)
		}
	}
	for i, b := range m.Bridges {
		if b.LeanFile != "" && !filepath.IsAbs(b.LeanFile) {
			m.Bridges[i].LeanFile = filepath.Join(base, b.LeanFile)
		}
	}
	return &m, nil
}

// Options configures a cross-boundary [Run] of goleanvet.
type Options struct {
	// LeanRoot is the optional Lean 4 Lake workspace root.
	LeanRoot string
	// GoDirs lists one or more Go package directories participating in the
	// Go-to-Lean bridge, extractor, or runner layer.
	GoDirs []string
	// BridgeFiles optionally pins explicit Lean @[export] bridge .lean files.
	BridgeFiles []string
	// Manifest optionally supplies declared bridge contracts, tracked IR field
	// names, and Lean subsystems to check for reachability.
	Manifest *Manifest
	// TrackedFields adds domain-specific IR struct field names to check for
	// write-only drops (in addition to generic "guard", "predicate", "pred").
	TrackedFields []string
	// Subsystems lists relative Lean subdirectories under LeanRoot that must be
	// referenced by at least one inspected Go bridge package.
	Subsystems []string
	// Fast selects source/AST preview mode (mode="fast-preview") and skips
	// .olean environment inspection when RunLeanVet is true.
	Fast bool
	// RunLeanVet runs leanvet against LeanRoot and merges its diagnostics.
	RunLeanVet bool
	// LeanModules lists Lean modules for full environment inspection when
	// RunLeanVet is true and Fast is false.
	LeanModules []string
	// ExcludeModules explicitly omits modules from full Lean inspection.
	ExcludeModules []string
	// Policy controls axiom checking when RunLeanVet is true and Fast is false.
	Policy *axioms.AxiomPolicy
}

type parsedGoPkg struct {
	info  *types.Info
	dir   string
	name  string
	fset  *token.FileSet
	files []*parsedGoFile
}

type parsedGoFile struct {
	path string
	rel  string
	src  string
	ast  *ast.File
}

// Run executes goleanvet cross-boundary analyzers (and optionally leanvet) and
// returns a finalized [vet.Report] with populated denominator counts.
// It returns an error when zero artifacts are examined.
func Run(ctx context.Context, opts Options) (*vet.Report, error) {
	if opts.Manifest != nil {
		if opts.LeanRoot == "" {
			opts.LeanRoot = opts.Manifest.LeanRoot
		}
		if len(opts.GoDirs) == 0 {
			opts.GoDirs = append([]string(nil), opts.Manifest.GoDirs...)
		}
		opts.TrackedFields = append(append([]string(nil), opts.TrackedFields...), opts.Manifest.TrackedFields...)
		opts.Subsystems = append(append([]string(nil), opts.Subsystems...), opts.Manifest.Subsystems...)
	}

	if len(opts.GoDirs) == 0 && opts.LeanRoot == "" {
		return nil, fmt.Errorf("goleanvet: at least one of GoDirs or LeanRoot must be set")
	}

	if (len(opts.LeanModules) > 0 || len(opts.ExcludeModules) > 0 || opts.Policy != nil) && (opts.Fast || !opts.RunLeanVet || opts.LeanRoot == "") {
		return nil, fmt.Errorf("goleanvet: modules require enabled Lean inspection and a root")
	}
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	var absLeanRoot string
	if opts.LeanRoot != "" {
		var err error
		absLeanRoot, err = filepath.Abs(opts.LeanRoot)
		if err == nil {
			absLeanRoot, err = filepath.EvalSymlinks(absLeanRoot)
		}
		if err != nil {
			return nil, fmt.Errorf("goleanvet: abs lean root: %w", err)
		}
	}

	pkgs, totalGoFiles, err := loadGoPackages(opts.GoDirs)
	if err != nil {
		return nil, err
	}

	mode := "fast-preview"
	if !opts.Fast && opts.RunLeanVet && absLeanRoot != "" {
		mode = "full"
	}

	var coverage vet.Coverage
	var fields []vet.Diagnostic
	for _, pkg := range pkgs {
		for _, f := range pkg.files {
			coverage.Files = append(coverage.Files, f.path)
		}
		ds, ok := fieldChecks(pkg, opts.TrackedFields)
		fields = append(fields, ds...)
		if !ok {
			coverage.Limitations = append(coverage.Limitations, "partial Go type information in "+pkg.dir)
		}
	}
	if len(pkgs) == 0 {
		coverage.Skipped = append(coverage.Skipped, "dead-unknown", "dropped-fields", "bridge-islands")
	}
	bridges, contracts, err := bridgeInputs(absLeanRoot, opts.BridgeFiles, opts.Manifest)
	if err != nil {
		return nil, err
	}
	coverage.Files = append(coverage.Files, bridges...)
	if len(bridges) == 0 || len(pkgs) == 0 {
		coverage.Skipped = append(coverage.Skipped, "lean-wire-parity")
	}
	var analyzers []vet.Analyzer
	if len(pkgs) > 0 {
		analyzers = []vet.Analyzer{
			vet.Func{Rule: "dead-unknown", Fn: func(ctx context.Context, _ vet.Target) ([]vet.Diagnostic, error) {
				return checkDeadUnknown(pkgs), nil
			}},
			vet.Func{Rule: "dropped-fields", Fn: func(ctx context.Context, _ vet.Target) ([]vet.Diagnostic, error) {
				return checkDroppedFields(pkgs), nil
			}},
			vet.Func{Rule: "bridge-islands", Fn: func(ctx context.Context, _ vet.Target) ([]vet.Diagnostic, error) {
				return checkBridgeIslands(pkgs, absLeanRoot, opts.Subsystems)
			}},
		}

	}
	if len(pkgs) > 0 || contracts != nil {
		analyzers = append(analyzers, vet.Func{Rule: "wire-parity", Fn: func(ctx context.Context, _ vet.Target) ([]vet.Diagnostic, error) {
			return checkWireParity(pkgs, bridges, contracts, &coverage)
		}})
	} else {
		coverage.Skipped = append(coverage.Skipped, "wire-parity")
	}
	rep, err := vet.Run(ctx, "goleanvet", mode, vet.Target{
		LeanRoot: absLeanRoot,
		GoDirs:   opts.GoDirs,
		Fast:     opts.Fast,
	}, analyzers...)
	if err != nil {
		return nil, err
	}
	rep.Examined.GoPackages = len(pkgs)
	rep.Examined.GoFiles = totalGoFiles
	if !opts.RunLeanVet || absLeanRoot == "" {
		rep.Examined.LeanFiles = len(bridges)
	}

	rep.Coverage.Merge(coverage)
	rep.Diagnostics = append(rep.Diagnostics, fields...)
	if opts.RunLeanVet && absLeanRoot != "" {
		lrep, err := leanvet.Run(ctx, leanvet.Options{
			Root:           absLeanRoot,
			Modules:        opts.LeanModules,
			ExcludeModules: opts.ExcludeModules,
			Policy:         opts.Policy,
			Fast:           opts.Fast,
		})
		if err != nil {
			return nil, err
		}
		rep.MergeExamined(lrep.Examined)
		rep.Coverage.Merge(lrep.Coverage)
		rep.Diagnostics = append(rep.Diagnostics, lrep.Diagnostics...)
	} else {
		rep.Coverage.Skipped = append(rep.Coverage.Skipped, "leanvet")
	}

	if len(rep.Coverage.Executed) == 0 {
		return nil, fmt.Errorf("goleanvet: no checks selected")
	}
	rep.Finalize()
	return rep, nil
}

func loadGoPackages(dirs []string) ([]*parsedGoPkg, int, error) {
	var pkgs []*parsedGoPkg
	totalFiles := 0
	for _, rawDir := range dirs {
		absDir, err := filepath.Abs(rawDir)
		if err != nil {
			return nil, 0, fmt.Errorf("goleanvet: abs %s: %w", rawDir, err)
		}
		entries, err := os.ReadDir(absDir)
		if err != nil {
			return nil, 0, fmt.Errorf("goleanvet: readdir %s: %w", absDir, err)
		}
		fset := token.NewFileSet()
		pkg := &parsedGoPkg{dir: absDir, fset: fset}
		for _, e := range entries {
			if e.IsDir() || !strings.HasSuffix(e.Name(), ".go") || strings.HasSuffix(e.Name(), "_test.go") {
				continue
			}
			full := filepath.Join(absDir, e.Name())
			data, err := os.ReadFile(full)
			if err != nil {
				return nil, 0, fmt.Errorf("goleanvet: read %s: %w", full, err)
			}
			f, err := parser.ParseFile(fset, full, data, parser.ParseComments)
			if err != nil {
				return nil, 0, fmt.Errorf("goleanvet: parse %s: %w", full, err)
			}
			if pkg.name == "" {
				pkg.name = f.Name.Name
			}
			pkg.files = append(pkg.files, &parsedGoFile{
				path: full,
				rel:  filepath.ToSlash(filepath.Join(filepath.Base(absDir), e.Name())),
				src:  string(data),
				ast:  f,
			})
			totalFiles++
		}
		sort.Slice(pkg.files, func(i, j int) bool { return pkg.files[i].path < pkg.files[j].path })
		if len(pkg.files) == 0 {
			return nil, 0, fmt.Errorf("goleanvet: no non-test Go files in %s", absDir)
		} else {
			pkgs = append(pkgs, pkg)
		}
	}
	return pkgs, totalFiles, nil
}

func posFileLine(fset *token.FileSet, pos token.Pos, fallback string) (string, int) {
	if !pos.IsValid() {
		return fallback, 0
	}
	p := fset.Position(pos)
	if p.Filename == "" {
		return fallback, p.Line
	}
	return p.Filename, p.Line
}
