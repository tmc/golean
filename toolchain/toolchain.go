package toolchain

import (
	"context"
	"crypto/sha256"
	"embed"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"regexp"
	"runtime"
	"strings"
)

//go:embed releases/*.json
var profiles embed.FS

var exact = regexp.MustCompile(`^v4\.[0-9]+\.[0-9]+(-rc[0-9]+)?$`)

// Profile records the inputs for generating bindings on one target.
type Profile struct {
	Release     string            `json:"release"`
	Revision    string            `json:"revision"`
	Platform    string            `json:"platform"`
	Lake        string            `json:"lake"`
	Headers     map[string]string `json:"headers"`
	Counter     string            `json:"counter,omitempty"`
	Retire      []string          `json:"retire,omitempty"`
	Unavailable []string          `json:"unavailable,omitempty"`
}

// Toolchain is a checked installation. Use Subprocess for commands and Project for native checks.
type Toolchain struct {
	Root    string
	Profile Profile
}

func (t Toolchain) validTool(name string) bool {
	return filepath.IsAbs(t.Root) && filepath.IsLocal(name) && filepath.Base(name) == name && name != "."
}

// ToolPath returns the absolute path to a bundled executable.
// It never searches PATH. Use Command to run it with the toolchain environment.
func (t Toolchain) ToolPath(name string) (string, error) {
	if !t.validTool(name) {
		return "", fmt.Errorf("invalid toolchain command %q", name)
	}
	path, err := exec.LookPath(filepath.Join(t.Root, "bin", name))
	if err != nil {
		return "", err
	}
	info, err := os.Stat(path)
	if err != nil {
		return "", err
	}
	if !info.Mode().IsRegular() {
		return "", fmt.Errorf("%s is not a regular file", path)
	}
	return path, nil
}

// Command constructs a command using this installation. Set Dir before
// running it. Only tools from the selected bin directory are accepted.
func (t Toolchain) Command(ctx context.Context, name string, args ...string) *exec.Cmd {
	cmd := exec.CommandContext(ctx, filepath.Join(t.Root, "bin", name), args...)
	if !t.validTool(name) {
		cmd.Err = fmt.Errorf("invalid toolchain command %q", name)
	}
	for _, s := range os.Environ() {
		k, _, _ := strings.Cut(s, "=")
		if k == "PATH" || k == "ELAN_TOOLCHAIN" || k == "PWD" || strings.HasPrefix(k, "LEAN_") || strings.HasPrefix(k, "LAKE_") || strings.HasPrefix(k, "DYLD_") || strings.HasPrefix(k, "LD_") {
			continue
		}
		cmd.Env = append(cmd.Env, s)
	}
	cmd.Env = append(cmd.Env, "LEAN_SYSROOT="+t.Root, "PATH="+filepath.Join(t.Root, "bin")+string(os.PathListSeparator)+os.Getenv("PATH"))
	return cmd
}

// Inspect reads metadata for a candidate from the local elan installation.
// It does not approve that candidate for use.
func Inspect(ctx context.Context, label string) (Toolchain, error) {
	t, err := installation(ctx, label)
	if err != nil {
		return Toolchain{}, err
	}
	p := &t.Profile
	p.Headers = make(map[string]string)
	for _, h := range []string{"lean/config.h", "lean/lean.h", "lean/mimalloc.h", "lean/version.h"} {
		data, err := os.ReadFile(filepath.Join(t.Root, "include", h))
		if err != nil {
			return Toolchain{}, err
		}
		p.Headers[h] = fmt.Sprintf("%x", sha256.Sum256(data))
		if h == "lean/lean.h" && !strings.Contains(string(data), "#define LEAN_RC_STICKY ") {
			p.Counter = "legacy"
		}
	}
	return t, nil
}

func installation(ctx context.Context, label string) (Toolchain, error) {
	if !exact.MatchString(label) {
		return Toolchain{}, fmt.Errorf("expected an exact Lean 4 release, got %q", label)
	}
	home := os.Getenv("ELAN_HOME")
	if home == "" {
		dir, err := os.UserHomeDir()
		if err != nil {
			return Toolchain{}, err
		}
		home = filepath.Join(dir, ".elan")
	}
	root, err := filepath.Abs(filepath.Join(home, "toolchains", "leanprover--lean4---"+label))
	if err != nil {
		return Toolchain{}, err
	}
	t := Toolchain{Root: root}
	p := Profile{Release: label, Platform: runtime.GOOS + "-" + runtime.GOARCH}
	for _, q := range []struct {
		tool, flag string
		dest       *string
	}{{"lean", "--short-version", &p.Release}, {"lean", "--githash", &p.Revision}, {"lake", "--version", &p.Lake}} {
		out, err := t.Command(ctx, q.tool, q.flag).Output()
		if os.IsNotExist(err) {
			return Toolchain{}, fmt.Errorf("%s %s: %w (run elan toolchain install leanprover/lean4:%s)", label, q.tool, err, label)
		}
		if err != nil {
			return Toolchain{}, fmt.Errorf("%s %s: %w", label, q.tool, err)
		}
		*q.dest = strings.TrimSpace(string(out))
	}
	if "v"+p.Release != label || !strings.Contains(p.Lake, "(Lean version "+p.Release+")") || !regexp.MustCompile("^[a-f0-9]{40}$").MatchString(p.Revision) {
		return Toolchain{}, fmt.Errorf("inconsistent Lean installation %s", root)
	}
	p.Release = label
	t.Profile = p
	return t, nil
}

// ErrNoProfile indicates that no native profile exists for this release and platform.
var ErrNoProfile = errors.New("unsupported Lean release")

// Open checks an exact release against the reviewed, embedded profile.
func Open(ctx context.Context, label string) (Toolchain, error) {
	if !exact.MatchString(label) {
		return Toolchain{}, fmt.Errorf("invalid release %q", label)
	}
	b, err := profiles.ReadFile(profilePath(label, runtime.GOOS, runtime.GOARCH))
	if os.IsNotExist(err) {
		return Toolchain{}, fmt.Errorf("%w %s", ErrNoProfile, label)
	}
	if err != nil {
		return Toolchain{}, err
	}
	var want Profile
	if err := json.Unmarshal(b, &want); err != nil {
		return Toolchain{}, err
	}
	t, err := Inspect(ctx, label)
	if err != nil {
		return Toolchain{}, err
	}
	t.Profile.Retire = want.Retire
	t.Profile.Unavailable = want.Unavailable
	if !reflect.DeepEqual(t.Profile, want) {
		return Toolchain{}, fmt.Errorf("%s: expected %+v, observed %+v", t.Root, want, t.Profile)
	}
	return t, nil
}

// Project opens the exact release named by dir/lean-toolchain.
func Project(ctx context.Context, dir string) (Toolchain, error) {
	label, err := projectRelease(dir)
	if err != nil {
		return Toolchain{}, err
	}
	return Open(ctx, label)
}

// Subprocess selects the project's pinned Lean and Lake for running commands.
// It checks installed versions and enforces the embedded revision when known.
// For other exact releases the caller trusts the local installation. GoLean
// probes its workers before use. Native bindings still require Project.
func Subprocess(ctx context.Context, dir string) (Toolchain, error) {
	label, err := projectRelease(dir)
	if err != nil {
		return Toolchain{}, err
	}
	want, err := reviewedRevision(label)
	if err != nil {
		return Toolchain{}, err
	}
	t, err := installation(ctx, label)
	if err != nil {
		return Toolchain{}, err
	}
	if want != "" && t.Profile.Revision != want {
		return Toolchain{}, fmt.Errorf("%s: expected revision %s, observed %s", label, want, t.Profile.Revision)
	}
	return t, nil
}

// ReviewedRevision reports whether the revision matches an embedded release.
// It makes no claim about the native ABI.
func (t Toolchain) ReviewedRevision() bool {
	rev, err := reviewedRevision(t.Profile.Release)
	return err == nil && rev != "" && rev == t.Profile.Revision
}

func reviewedRevision(label string) (string, error) {
	if !exact.MatchString(label) {
		return "", fmt.Errorf("invalid release %q", label)
	}
	// Revisions are common to all platforms.
	b, err := profiles.ReadFile("releases/" + label + ".json")
	if os.IsNotExist(err) {
		b, err = profiles.ReadFile("releases/" + label + "-subprocess.json")
	}
	if os.IsNotExist(err) {
		return "", nil
	}
	if err != nil {
		return "", err
	}
	var p Profile
	if err := json.Unmarshal(b, &p); err != nil {
		return "", err
	}
	if p.Release != label || p.Revision == "" {
		return "", fmt.Errorf("invalid embedded profile for %s", label)
	}
	return p.Revision, nil
}

func projectRelease(dir string) (string, error) {
	b, err := os.ReadFile(filepath.Join(dir, "lean-toolchain"))
	if err != nil {
		return "", err
	}
	pin := strings.TrimSpace(string(b))
	label, ok := strings.CutPrefix(pin, "leanprover/lean4:")
	if !ok {
		return "", fmt.Errorf("invalid lean-toolchain %q", pin)
	}
	if !exact.MatchString(label) {
		return "", fmt.Errorf("invalid release %q", label)
	}
	return label, nil
}

// Find returns the closest enclosing directory with a lean-toolchain file.
// A malformed local pin never falls back to an enclosing project.
func Find(dir string) (string, error) {
	d, err := filepath.Abs(dir)
	if err != nil {
		return "", err
	}
	for {
		_, err := os.Lstat(filepath.Join(d, "lean-toolchain"))
		if err == nil {
			return d, nil
		}
		if !os.IsNotExist(err) {
			return "", err
		}
		parent := filepath.Dir(d)
		if d == parent {
			return "", fmt.Errorf("no lean-toolchain above %s", dir)
		}
		d = parent
	}
}

func profilePath(label, goos, arch string) string {
	if goos == "darwin" && arch == "arm64" {
		return "releases/" + label + ".json"
	}
	return "releases/" + label + "-" + goos + "-" + arch + ".json"
}
