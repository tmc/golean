package replay

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strings"
)

// Nanoda exports theorems from root, requires every requested theorem in
// the export, and runs nanoda's independent kernel with only the listed
// axioms permitted. The caller chooses the axioms. Nanoda flattens quoted
// name components, so use a separate exact-name audit for axiom policy.
// Older Lean versions need matching lean4export and nanoda_bin on PATH.
func (p Project) Nanoda(ctx context.Context, root string, theorems, axioms []string) (Result, error) {
	r := Result{Checker: "nanoda"}
	if root == "" || strings.HasPrefix(root, "-") || len(theorems) == 0 {
		return r.failure(ctx, errors.New("nanoda requires a root module and theorem names"))
	}
	bin, err := p.binDir(ctx)
	if err != nil {
		return r.failure(ctx, err)
	}
	r.Path, r.SHA256, err = tool(bin, "nanoda_bin", "nanoda_bin")
	if err != nil {
		return r.unavailable(err, "nanoda_bin is not on PATH")
	}
	r.Exporter, r.ExporterSHA256, err = tool(bin, "leanexport", "lean4export")
	if err != nil {
		return r.unavailable(err, "lean4export is not on PATH")
	}
	before, err := p.inputs(ctx, p.Dir, root)
	if err != nil {
		return r.failure(ctx, err)
	}
	before.Theorems = slices.Clone(theorems)
	before.PermittedAxioms = nanodaNames(axioms)
	// The command may only be allowed to write inside the project.
	work, err := filepath.Abs(p.Dir)
	if err != nil {
		return r.failure(ctx, err)
	}
	dir, err := os.MkdirTemp(work, ".nanoda-*")
	if err != nil {
		return r.failure(ctx, err)
	}
	defer os.RemoveAll(dir)
	exportFile := filepath.Join(dir, "export.ndjson")
	f, err := os.Create(exportFile)
	if err != nil {
		return r.failure(ctx, err)
	}
	cmd := p.command(ctx, "lake", append([]string{"env", r.Exporter, root, "--"}, before.Theorems...)...)
	var diagnostics bytes.Buffer
	cmd.Stdout, cmd.Stderr = f, &diagnostics
	err = cmd.Run()
	if closeErr := f.Close(); err == nil {
		err = closeErr
	}
	// leanexport can report a panic and still exit successfully.
	if err != nil || bytes.Contains(diagnostics.Bytes(), []byte("PANIC")) {
		r.Detail = strings.TrimSpace(diagnostics.String())
		if err == nil {
			err = errors.New("exporter panic")
		}
		return r.failure(ctx, fmt.Errorf("lean4export %s: %w: %s", root, err, r.Detail))
	}
	f, err = os.Open(exportFile)
	if err != nil {
		return r.failure(ctx, err)
	}
	h := sha256.New()
	err = CheckExport(io.TeeReader(f, h), before.Theorems)
	f.Close()
	if err != nil {
		r.Detail = err.Error()
		return r.failure(ctx, fmt.Errorf("lean4export %s: %w", root, err))
	}
	before.ExportSHA256 = fmt.Sprintf("%x", h.Sum(nil))
	cfg, err := json.Marshal(map[string]any{
		"export_file_path":             exportFile,
		"num_threads":                  4,
		"permitted_axioms":             before.PermittedAxioms,
		"unpermitted_axiom_hard_error": true,
		"nat_extension":                true,
		"string_extension":             true,
		"print_success_message":        true,
	})
	if err != nil {
		return r.failure(ctx, err)
	}
	cfgFile := filepath.Join(dir, "nanoda.json")
	if err := os.WriteFile(cfgFile, cfg, 0o600); err != nil {
		return r.failure(ctx, err)
	}
	out, err := p.command(ctx, r.Path, cfgFile).CombinedOutput()
	if err != nil {
		lines := strings.Split(strings.TrimSpace(string(out)), "\n")
		r.Detail = strings.Join(lines[max(0, len(lines)-5):], "\n")
		return r.failure(ctx, fmt.Errorf("nanoda: %w: %s", err, r.Detail))
	}
	if err := unchanged(cfgFile, fmt.Sprintf("%x", sha256.Sum256(cfg))); err != nil {
		return r.failure(ctx, err)
	}
	if err := unchanged(exportFile, before.ExportSHA256); err != nil {
		return r.failure(ctx, err)
	}
	return p.finish(ctx, r, p.Dir, before)
}

func nanodaNames(names []string) []string {
	unquote := strings.NewReplacer("«", "", "»", "")
	out := make([]string, len(names))
	for i, n := range names {
		out[i] = unquote.Replace(n)
	}
	return out
}
