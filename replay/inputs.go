package replay

import (
	"context"
	"encoding/hex"
	"fmt"
	"path/filepath"
	"slices"
	"strings"

	"github.com/tmc/golean/internal/buildinput"
)

// Inputs describes the built workspace observed during a successful replay.
// Modules lists local built modules, not a claim about external import resolution.
type Inputs struct {
	Root            string
	Revision        string   // Lean revision reported by Lake
	BuildSHA256     string   // workspace artifacts and configuration
	ProjectSHA256   string   // corresponding digest for Project.Dir
	Modules         []string // sorted module inventory
	Theorems        []string // requested Nanoda targets
	PermittedAxioms []string // exact names passed to Nanoda
	ExportSHA256    string   // Nanoda export bytes
}

func (p Project) inputs(ctx context.Context, workspace, root string) (*Inputs, error) {
	out, err := p.command(ctx, "lake", "env", "lean", "--githash").Output()
	if err != nil {
		return nil, fmt.Errorf("lake env lean --githash: %w", err)
	}
	rev := strings.TrimSpace(string(out))
	if _, err := hex.DecodeString(rev); err != nil || len(rev) != 40 {
		return nil, fmt.Errorf("invalid Lean revision %q", rev)
	}
	if p.Revision != "" && p.Revision != rev {
		return nil, fmt.Errorf("Lean revision %s, want %s", rev, p.Revision)
	}
	dir, err := filepath.Abs(p.Dir)
	if err != nil {
		return nil, err
	}
	work, err := filepath.Abs(workspace)
	if err != nil {
		return nil, err
	}
	sum, files, err := buildinput.Snapshot(ctx, work)
	if err != nil {
		return nil, err
	}
	project := sum
	if work != dir {
		project, _, err = buildinput.Snapshot(ctx, dir)
		if err != nil {
			return nil, err
		}
	}
	var modules []string
	for _, path := range files {
		const lib = "/.lake/build/lib/lean/"
		path = "/" + path
		i := strings.LastIndex(path, lib)
		if i < 0 || !strings.HasSuffix(path, ".olean") {
			continue
		}
		name := strings.TrimSuffix(path[i+len(lib):], ".olean")
		if name == "" || strings.HasPrefix(name, "-") {
			return nil, fmt.Errorf("invalid module name %q", name)
		}
		modules = append(modules, strings.ReplaceAll(name, "/", "."))
	}
	slices.Sort(modules)
	for i := 1; i < len(modules); i++ {
		if modules[i] == modules[i-1] {
			return nil, fmt.Errorf("ambiguous built module %q", modules[i])
		}
	}
	if !slices.Contains(modules, root) {
		return nil, fmt.Errorf("root module %s was not built in the workspace", root)
	}
	return &Inputs{
		Root:          root,
		Revision:      rev,
		Modules:       modules,
		BuildSHA256:   hex.EncodeToString(sum[:]),
		ProjectSHA256: hex.EncodeToString(project[:]),
	}, nil
}

func unchanged(path, want string) error {
	got, err := fileHash(path)
	if err != nil {
		return err
	}
	if got != want {
		return fmt.Errorf("%s changed during replay", path)
	}
	return nil
}

func (p Project) finish(ctx context.Context, r Result, workspace string, before *Inputs) (Result, error) {
	after, err := p.inputs(ctx, workspace, before.Root)
	if err != nil {
		return r.failure(ctx, err)
	}
	if before.Revision != after.Revision || before.BuildSHA256 != after.BuildSHA256 || before.ProjectSHA256 != after.ProjectSHA256 {
		return r.failure(ctx, fmt.Errorf("project inputs changed during replay"))
	}
	if err := unchanged(r.Path, r.SHA256); err != nil {
		return r.failure(ctx, err)
	}
	if r.Exporter != "" {
		if err := unchanged(r.Exporter, r.ExporterSHA256); err != nil {
			return r.failure(ctx, err)
		}
	}
	if err := ctx.Err(); err != nil {
		return r.failure(ctx, err)
	}
	r.Inputs = before
	r.Status = Passed
	return r, nil
}
