// Package replay runs external Lean kernel checkers on built Lake projects.
// Use trusted projects and tools. Replay does not rebuild sources, check
// statement correspondence or decide which assumptions a caller may accept.
package replay

import (
	"bytes"
	"context"
	"crypto/sha256"
	"embed"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"

	"strings"
)

// Project identifies a Lake project. The zero value uses the current
// directory, environment and ordinary unsandboxed process execution.
type Project struct {
	Dir string
	// Revision, when set, must match lake env lean --githash.
	Revision string
	// Env is the environment for child processes. Nil inherits the
	// current environment. As with exec.Command, executable lookup uses
	// the parent process's PATH.
	Env []string
	// Command returns an unstarted command, for example under a sandbox.
	// If supplied, it constructs every command, including Lake probes.
	Command func(ctx context.Context, dir string, env []string, name string, args ...string) *exec.Cmd
}

// Status describes a single checker run. Only Passed indicates success.
type Status string

const (
	Passed       Status = "passed"
	Missing      Status = "missing"      // checker or exporter unavailable
	Incompatible Status = "incompatible" // installed tool could not be used as an executable
	Failed       Status = "failed"       // rejection or other replay error
)

// Result records a single check. A non-passing result always has a non-nil
// accompanying error. Paths and SHA-256 hex digests identify executables
// observed around execution, excluding linked libraries. Inputs is populated
// only after successful replay with matching before and after snapshots.
type Result struct {
	Inputs                   *Inputs
	Checker                  string // leanchecker or nanoda
	Status                   Status
	Detail                   string
	Modules                  int // distinct modules requested of leanchecker
	Path, SHA256             string
	Exporter, ExporterSHA256 string // nanoda only
}

//go:embed *.go
var source embed.FS

// SourceHash returns the SHA-256 hex digest of this package's embedded
// non-test Go source. It excludes dependencies, builds and external tools.
func SourceHash() string {
	h := sha256.New()
	files, _ := source.ReadDir(".") // embed.FS always contains its root
	for _, file := range files {
		if strings.HasSuffix(file.Name(), "_test.go") {
			continue
		}
		b, _ := source.ReadFile(file.Name()) // matched by *.go
		fmt.Fprintf(h, "%s\x00%x\n", file.Name(), sha256.Sum256(b))
	}
	return fmt.Sprintf("%x", h.Sum(nil))
}

func (p Project) command(ctx context.Context, name string, args ...string) *exec.Cmd {
	if p.Command != nil {
		return p.Command(ctx, p.Dir, p.Env, name, args...)
	}
	cmd := exec.CommandContext(ctx, name, args...)
	cmd.Dir, cmd.Env = p.Dir, p.Env
	return cmd
}

func (p Project) binDir(ctx context.Context) (string, error) {
	out, err := p.command(ctx, "lake", "env", "lean", "--print-prefix").Output()
	if err != nil {
		var exit *exec.ExitError
		if errors.As(err, &exit) && len(exit.Stderr) != 0 {
			return "", fmt.Errorf("lean --print-prefix: %w: %s", err, bytes.TrimSpace(exit.Stderr))
		}
		return "", fmt.Errorf("lean --print-prefix: %w", err)
	}
	dir := strings.TrimSpace(string(out))
	if !filepath.IsAbs(dir) {
		return "", fmt.Errorf("invalid Lean prefix %q", dir)
	}
	return filepath.Join(dir, "bin"), nil
}

// tool prefers the executable in the selected Lean installation. An
// unusable bundled executable must not silently select another version.
func tool(bin, name, fallback string) (path, digest string, err error) {
	path, err = exec.LookPath(filepath.Join(bin, name))
	if errors.Is(err, fs.ErrNotExist) && fallback != "" {
		path, err = exec.LookPath(fallback)
	}
	if err != nil {
		return "", "", err
	}
	digest, err = fileHash(path)
	return path, digest, err
}

func fileHash(path string) (string, error) {
	info, err := os.Stat(path)
	if err != nil {
		return "", err
	}
	if !info.Mode().IsRegular() {
		return "", fmt.Errorf("%s is not a regular file", path)
	}
	f, err := os.Open(path)
	if err != nil {
		return "", err
	}
	defer f.Close()
	h := sha256.New()
	if _, err := io.Copy(h, f); err != nil {
		return "", err
	}
	return fmt.Sprintf("%x", h.Sum(nil)), nil
}

func (r Result) unavailable(err error, why string) (Result, error) {
	if errors.Is(err, fs.ErrNotExist) || errors.Is(err, exec.ErrNotFound) {
		r.Status, r.Detail = Missing, why
	} else {
		r.Status, r.Detail = Incompatible, err.Error()
	}
	return r, fmt.Errorf("kernel replay: %s: %w", r.Detail, err)
}

func (r Result) failure(ctx context.Context, err error) (Result, error) {
	r.Status = Failed
	if ctx.Err() != nil {
		err = ctx.Err()
	}
	if r.Detail == "" {
		r.Detail = err.Error()
	}
	return r, fmt.Errorf("kernel replay: %w", err)
}

// Leanchecker rechecks every module found in a .lake/build/lib/lean
// directory under workspace, including built dependencies. It requires
// root among those modules. The checker uses Lean's own kernel.
func (p Project) Leanchecker(ctx context.Context, workspace, root string) (Result, error) {
	r := Result{Checker: "leanchecker"}
	bin, err := p.binDir(ctx)
	if err != nil {
		return r.failure(ctx, err)
	}
	r.Path, r.SHA256, err = tool(bin, "leanchecker", "")
	if err != nil {
		return r.unavailable(err, "the Lean toolchain has no leanchecker")
	}
	before, err := p.inputs(ctx, workspace, root)
	if err != nil {
		return r.failure(ctx, err)
	}
	r.Modules = len(before.Modules)
	args := append([]string{"env", r.Path}, before.Modules...)
	out, err := p.command(ctx, "lake", args...).CombinedOutput()
	if err != nil {
		r.Detail = strings.TrimSpace(string(out))
		return r.failure(ctx, fmt.Errorf("leanchecker: %w: %s", err, out))
	}
	return p.finish(ctx, r, workspace, before)
}
