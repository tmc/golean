package main

import (
	"context"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"

	"github.com/tmc/golean/exp/internal/rehearse"
)

type project struct {
	Name    string   `json:"name"`
	Path    string   `json:"path"`
	LakeDir string   `json:"lakeDir,omitempty"`
	Modules []string `json:"modules"`
	From    string   `json:"from,omitempty"`
}

type projectResult struct {
	Project  project          `json:"project"`
	Verdict  rehearse.Verdict `json:"verdict"`
	Error    string           `json:"error,omitempty"`
	Report   *rehearse.Report `json:"report,omitempty"`
	PinPatch string           `json:"pinPatch,omitempty"`
}

type matrix struct {
	Schema   string          `json:"schema"`
	To       string          `json:"to"`
	Projects []projectResult `json:"projects"`
	Affected []string        `json:"affected"`
	ExitCode int             `json:"exitCode"`
}

func readProjects(path string) ([]project, error) {
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	dec := json.NewDecoder(f)
	dec.DisallowUnknownFields()
	var cfg struct {
		Projects []project `json:"projects"`
	}
	if err := dec.Decode(&cfg); err != nil {
		return nil, err
	}
	if _, err := dec.Token(); err != io.EOF {
		return nil, fmt.Errorf("unexpected data after projects")
	}
	if len(cfg.Projects) == 0 {
		return nil, fmt.Errorf("empty projects list")
	}
	seen := make(map[string]bool)
	for i := range cfg.Projects {
		p := &cfg.Projects[i]
		if strings.TrimSpace(p.Name) == "" || strings.TrimSpace(p.Path) == "" || len(p.Modules) == 0 {
			return nil, fmt.Errorf("project %d requires name, path and modules", i+1)
		}
		if seen[p.Name] {
			return nil, fmt.Errorf("duplicate project %q", p.Name)
		}
		seen[p.Name] = true
		if !rehearse.ValidLakeDir(p.LakeDir) {
			return nil, fmt.Errorf("project %q: invalid lakeDir %q", p.Name, p.LakeDir)
		}
		if p.From != "" && !rehearse.IsExactRelease(p.From) {
			return nil, fmt.Errorf("project %q: invalid from %q", p.Name, p.From)
		}
		for _, mod := range p.Modules {
			if strings.TrimSpace(mod) == "" || strings.HasPrefix(mod, "-") || strings.ContainsAny(mod, "/\\\r\n") {
				return nil, fmt.Errorf("project %q: invalid module %q", p.Name, mod)
			}
		}
		if !filepath.IsAbs(p.Path) {
			p.Path = filepath.Join(filepath.Dir(path), p.Path)
		}
	}
	return cfg.Projects, nil
}

type runner func(context.Context, rehearse.Options) (*rehearse.Report, error)

func runProjects(ctx context.Context, file string, opts rehearse.Options, strict, asJSON bool, stdout, stderr io.Writer, execute runner) int {
	if !opts.TrustSample || !rehearse.IsExactRelease(opts.To) {
		fmt.Fprintln(stderr, "rehearse: -projects requires -trust-sample and an exact -to release")
		return 2
	}
	if opts.From != "" || opts.FromProfilePath != "" || opts.SampleDir != "" || len(opts.SampleModules) != 0 || opts.SkipSample {
		fmt.Fprintln(stderr, "rehearse: -projects conflicts with -from, -from-profile, -sample, -mod and -skip-sample")
		return 2
	}
	projects, err := readProjects(file)
	if err != nil {
		fmt.Fprintf(stderr, "rehearse: read projects: %v\n", err)
		return 2
	}
	m := matrix{Schema: "golean.rehearse.projects/v1", To: opts.To, Affected: []string{}}
	for _, p := range projects {
		r := projectResult{Project: p}
		if err := r.run(ctx, opts, execute); err != nil {
			r.Error = err.Error()
			r.Verdict = rehearse.VerdictIncompleteCoverage
		}
		if err := ctx.Err(); err != nil {
			fmt.Fprintf(stderr, "rehearse: %v\n", err)
			return 2
		}
		m.Projects = append(m.Projects, r)
		switch r.Verdict {
		case rehearse.VerdictPassed, rehearse.VerdictPassedWithExpectedChanges:
			continue
		case rehearse.VerdictFailed:
			m.ExitCode = 1
		default:
			if strict {
				m.ExitCode = 1
			} else if m.ExitCode == 0 {
				m.ExitCode = 2
			}
		}
		m.Affected = append(m.Affected, p.Name)
	}
	if err := m.write(stdout, asJSON); err != nil {
		fmt.Fprintf(stderr, "rehearse: write projects: %v\n", err)
		return 2
	}
	return m.ExitCode
}

func (r *projectResult) run(ctx context.Context, opts rehearse.Options, execute runner) error {
	if err := ctx.Err(); err != nil {
		return err
	}
	p := &r.Project
	root, err := os.OpenRoot(p.Path)
	if err != nil {
		return err
	}
	defer root.Close()
	pin := filepath.Join(p.LakeDir, "lean-toolchain")
	info, err := root.Lstat(pin)
	if err != nil {
		return err
	}
	if !info.Mode().IsRegular() {
		return fmt.Errorf("expected regular file at %s", pin)
	}
	data, err := root.ReadFile(pin)
	if err != nil {
		return err
	}
	const prefix = "leanprover/lean4:"
	from := strings.TrimSuffix(strings.TrimPrefix(string(data), prefix), "\n")
	if !rehearse.IsExactRelease(from) || string(data) != prefix+from+"\n" {
		return fmt.Errorf("expected one newline-terminated %sv4.x.y pin in %s", prefix, pin)
	}
	if p.From != "" && p.From != from {
		return fmt.Errorf("lean-toolchain pins %s, expected %s", from, p.From)
	}
	p.From = from

	// Take a single source snapshot so both builds see the same inputs.
	dir, err := os.MkdirTemp("", "golean-project-*")
	if err != nil {
		return err
	}
	defer os.RemoveAll(dir)
	if err := rehearse.CopySampleTree(p.Path, dir, p.LakeDir, from); err != nil {
		return err
	}
	opts.From, opts.SampleDir, opts.SampleModules = from, dir, p.Modules
	opts.SampleLakeDir = p.LakeDir
	rep, err := execute(ctx, opts)
	if err != nil {
		return err
	}
	if rep == nil || rep.From != from || rep.To != opts.To {
		return fmt.Errorf("missing or mismatched release report")
	}
	r.Report = rep
	if rep.Sample != nil {
		rep.Sample.SampleDir = filepath.Join(p.Path, p.LakeDir)
	}
	r.Verdict = rep.Verdict
	if rep.Verdict != rehearse.VerdictPassed && rep.Verdict != rehearse.VerdictPassedWithExpectedChanges {
		return nil
	}
	s := rep.Sample
	if s == nil || !s.Trusted || rep.DeclDiff == nil || (rep.DeclDiff.Status != rehearse.StatusPassed && rep.DeclDiff.Status != rehearse.StatusExpectedChange) {
		return fmt.Errorf("missing sample or declaration comparison")
	}
	for _, side := range []*rehearse.SampleSideResult{s.From, s.To} {
		if side == nil || !side.BuildPassed || side.Leanvet == nil || !side.Leanvet.Complete {
			return fmt.Errorf("missing build or audit evidence")
		}
		for _, module := range p.Modules {
			if side.BuildSHA256ByMod[module] == "" {
				return fmt.Errorf("%s: no declaration evidence for %s", side.Label, module)
			}
		}
	}
	if !opts.SkipNative && (rep.Native == nil || rep.Native.To == nil || rep.Native.To.Status != rehearse.StatusPassed) {
		return fmt.Errorf("missing target native verification")
	}
	if opts.SkipNative || from == opts.To {
		return nil
	}
	// Produce a patch in the report only. Refuse a stale source pin.
	now, err := root.ReadFile(pin)
	if err != nil {
		return err
	}
	if string(now) != string(data) {
		return fmt.Errorf("lean-toolchain changed during rehearsal")
	}
	path := filepath.ToSlash(pin)
	r.PinPatch = fmt.Sprintf("--- a/%s\n+++ b/%s\n@@ -1 +1 @@\n-%s+%s%s\n", path, path, data, prefix, opts.To)
	return nil
}

func (m *matrix) write(w io.Writer, asJSON bool) error {
	if asJSON {
		enc := json.NewEncoder(w)
		enc.SetIndent("", "  ")
		return enc.Encode(m)
	}
	var b strings.Builder
	for _, r := range m.Projects {
		fmt.Fprintf(&b, "%s (%s -> %s) %s [%s]\n", r.Project.Name, r.Project.From, m.To, r.Verdict, strings.Join(r.Project.Modules, ", "))
		if r.Error != "" {
			fmt.Fprintln(&b, r.Error)
		}
		if r.Report != nil {
			if err := rehearse.WriteText(&b, r.Report); err != nil {
				return err
			}
		}
		if r.PinPatch != "" {
			fmt.Fprintf(&b, "\nProposed patch for %s\n%s", r.Project.Path, r.PinPatch)
		}
	}
	fmt.Fprintf(&b, "\n%d projects, %d affected [%s]\n", len(m.Projects), len(m.Affected), strings.Join(m.Affected, ", "))
	_, err := io.WriteString(w, b.String())
	return err
}
