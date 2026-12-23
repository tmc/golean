package toolchain

import (
	"crypto/sha256"
	"embed"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
)

//go:embed runtime-*.sha256
var runtimes embed.FS

// RuntimePath returns the expected shared library path for this installation.
// It does not load or validate the file.
func (t Toolchain) RuntimePath() string {
	name := "libleanshared.so"
	if strings.HasPrefix(t.Profile.Platform, "darwin-") {
		name = "libleanshared.dylib"
	}
	return filepath.Join(t.Root, "lib", "lean", name)
}

// CheckRuntime returns the observed SHA-256 digest and an error if this
// release and platform have no matching reviewed native runtime.
func (t Toolchain) CheckRuntime() (string, error) {
	sum, err := runtimeDigest(t.RuntimePath())
	if err != nil {
		return "", err
	}
	return sum, checkRuntime(t.Profile, sum)
}

func runtimeDigest(path string) (string, error) {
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

func checkRuntime(p Profile, sum string) error {
	name := "runtime-" + p.Release + "-" + p.Platform + ".sha256"
	b, err := runtimes.ReadFile(name)
	if err != nil {
		return fmt.Errorf("unqualified runtime: %w", err)
	}
	if strings.TrimSpace(string(b)) != sum {
		return fmt.Errorf("runtime differs from %s: observed %s", name, sum)
	}
	return nil
}
