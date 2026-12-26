package editor

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
)

// confine rewrites the command in place to preserve the caller's context.
func confine(cmd *exec.Cmd, root string) error {
	if cmd.Err != nil {
		return cmd.Err
	}
	home, err := os.UserHomeDir()
	if err != nil {
		return err
	}
	homeReal, err := filepath.EvalSymlinks(home)
	if err != nil {
		return err
	}
	ws, err := filepath.EvalSymlinks(cmd.Dir)
	if err != nil {
		return err
	}
	tc, err := filepath.EvalSymlinks(root)
	if err != nil {
		return err
	}
	for _, p := range []string{home, homeReal, ws, tc} {
		if !filepath.IsAbs(p) || strings.ContainsAny(p, "\r\n") {
			return fmt.Errorf("invalid sandbox path %q", p)
		}
	}
	if inside(ws, homeReal) || inside(tc, homeReal) || inside(ws, tc) {
		return errors.New("sandbox workspace and toolchain must not expose home or grant writes to toolchain")
	}
	var args []string
	switch runtime.GOOS {
	case "darwin":
		args = []string{"/usr/bin/sandbox-exec", "-p", seatbelt(home, homeReal, ws, tc)}
	case "linux":
		bwrap, err := exec.LookPath("bwrap")
		if err != nil {
			return err
		}
		args = []string{bwrap, "--die-with-parent", "--unshare-all",
			"--ro-bind", "/", "/", "--dev", "/dev", "--proc", "/proc",
			"--tmpfs", homeReal, "--bind", ws, ws, "--ro-bind", tc, tc,
			"--chdir", ws, "--"}
	default:
		return fmt.Errorf("unsupported editor sandbox on %s", runtime.GOOS)
	}
	cmd.Env = []string{"HOME=" + home, "TMPDIR=" + ws, "LEAN_SYSROOT=" + tc,
		"PATH=" + filepath.Join(tc, "bin") + ":/usr/bin:/bin"}
	cmd.Args = append(append(args, cmd.Path), cmd.Args[1:]...)
	cmd.Path = args[0]
	return nil
}

func inside(dir, path string) bool {
	rel, err := filepath.Rel(dir, path)
	return err == nil && filepath.IsLocal(rel)
}

func seatbelt(homeOrig, homeReal, ws, tc string) string {
	q := strings.NewReplacer(`\`, `\\`, `"`, `\"`)
	var b strings.Builder
	b.WriteString("(version 1)\n")
	b.WriteString("(allow default)\n")
	b.WriteString("(deny network*)\n")
	b.WriteString("(deny file-write*)\n")
	b.WriteString("(allow file-write*\n")
	fmt.Fprintf(&b, "  (subpath \"%s\")\n", q.Replace(ws))
	b.WriteString("  (literal \"/dev/null\")\n")
	b.WriteString("  (literal \"/dev/stdout\")\n")
	b.WriteString("  (literal \"/dev/stderr\")\n")
	b.WriteString("  (literal \"/dev/tty\")\n")
	b.WriteString("  (literal \"/dev/dtracehelper\")\n")
	b.WriteString("  (regex #\"^/dev/fd/\"))\n")

	// Deny all reads under HOME (both raw and symlink-resolved forms).
	b.WriteString("(deny file-read*\n")
	fmt.Fprintf(&b, "  (subpath \"%s\")\n", q.Replace(homeReal))
	if homeOrig != homeReal {
		fmt.Fprintf(&b, "  (subpath \"%s\")\n", q.Replace(homeOrig))
	}
	b.WriteString(")\n")

	// Allow traversal to the project and toolchain within the home directory.
	ancestors := collectAncestors(homeReal, ws, tc)
	if len(ancestors) > 0 {
		b.WriteString("(allow file-read-metadata\n")
		for _, a := range ancestors {
			fmt.Fprintf(&b, "  (literal \"%s\")\n", q.Replace(a))
		}
		b.WriteString(")\n")
	}

	b.WriteString("(allow file-read*\n")
	fmt.Fprintf(&b, "  (subpath \"%s\")\n", q.Replace(ws))
	fmt.Fprintf(&b, "  (subpath \"%s\")\n", q.Replace(tc))
	b.WriteString(")\n")
	return b.String()
}

func collectAncestors(home string, paths ...string) []string {
	var out []string
	prefix := home + string(filepath.Separator)
	for _, p := range paths {
		if !strings.HasPrefix(p, prefix) {
			continue
		}
		for cur := filepath.Dir(p); cur != "/" && cur != "."; cur = filepath.Dir(cur) {
			if cur == home || strings.HasPrefix(cur, prefix) {
				if !slices.Contains(out, cur) {
					out = append(out, cur)
				}
			}
			if cur == home {
				break
			}
		}
	}
	return out
}
