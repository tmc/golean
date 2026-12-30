package lean_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"testing"
	"unicode"

	"github.com/tmc/golean/liblean"
)

func TestIntegrationConsumerShort(t *testing.T) {
	consumerDir := filepath.Join("testdata", "consumer")
	// go test already builds all packages; running vet once followed by
	// go test -vet=off avoids duplicate compile and vet passes.
	for _, args := range [][]string{
		{"vet", "./..."},
		{"test", "-vet=off", "-short", "-count=1", "./..."},
	} {
		cmd := exec.CommandContext(t.Context(), "go", args...)
		cmd.Dir = consumerDir
		cmd.Env = append(os.Environ(), "GOWORK=off")
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("consumer go %v failed: %v\n%s", args, err, out)
		}
	}
}

func TestIntegrationNoExpImports(t *testing.T) {
	publicPkgs := []string{
		".",
		"./expr",
		"./environment",
		"./editor",
		"./proof",
		"./replay",
		"./lake",
		"./toolchain",
		"./worker",
		"./compiler",
		"./liblean",
		"./cmd/golean",
	}
	args := append([]string{"list", "-f", "{{.ImportPath}} => {{range .Deps}}{{.}} {{end}}"}, publicPkgs...)
	cmd := exec.CommandContext(t.Context(), "go", args...)
	cmd.Env = append(os.Environ(), "GOWORK=off")
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("go list public packages: %v\n%s", err, out)
	}
	for line := range strings.SplitSeq(strings.TrimSpace(string(out)), "\n") {
		pkg, deps, ok := strings.Cut(line, " => ")
		if !ok {
			continue
		}
		for dep := range strings.FieldsSeq(deps) {
			if dep == "github.com/tmc/golean/exp" || strings.HasPrefix(dep, "github.com/tmc/golean/exp/") {
				t.Fatalf("public v1-track package %s imports experimental package %s", pkg, dep)
			}
		}
	}
}

func TestIntegrationExamplesBuildAndVet(t *testing.T) {
	outDir := t.TempDir()
	examples := []string{
		"./examples/hello",
		"./examples/verify",
		"./examples/native",
		"./examples/repair",
		"./examples/callbacks",
	}
	buildArgs := append([]string{"build", "-o", outDir + string(filepath.Separator)}, examples...)
	buildCmd := exec.CommandContext(t.Context(), "go", buildArgs...)
	buildCmd.Env = append(os.Environ(), "GOWORK=off")
	if out, err := buildCmd.CombinedOutput(); err != nil {
		t.Fatalf("go build examples failed: %v\n%s", err, out)
	}
	vetArgs := append([]string{"vet"}, examples...)
	vetCmd := exec.CommandContext(t.Context(), "go", vetArgs...)
	vetCmd.Env = append(os.Environ(), "GOWORK=off")
	if out, err := vetCmd.CombinedOutput(); err != nil {
		t.Fatalf("go vet examples failed: %v\n%s", err, out)
	}
}

func TestIntegrationDocLinksAndAnchors(t *testing.T) {
	requiredDocs := []string{
		"docs/stability.md",
		"docs/concurrency.md",
		"docs/expressions.md",
		"docs/callbacks.md",
	}
	for _, path := range requiredDocs {
		info, err := os.Stat(path)
		if err != nil || info.Size() == 0 {
			t.Fatalf("required doc %s missing or empty: %v", path, err)
		}
	}

	docFiles, err := filepath.Glob("docs/*.md")
	if err != nil {
		t.Fatal(err)
	}
	if len(docFiles) == 0 {
		t.Fatal("no markdown files found in docs/")
	}

	linkRe := regexp.MustCompile(`\[[^\]]*\]\(([^)]+)\)`)
	anchorCache := make(map[string]map[string]bool)

	for _, docPath := range docFiles {
		raw, err := os.ReadFile(docPath)
		if err != nil {
			t.Fatal(err)
		}
		lines := stripFencedCodeLines(string(raw))
		for lineNo, line := range lines {
			for _, m := range linkRe.FindAllStringSubmatch(line, -1) {
				target := strings.TrimSpace(m[1])
				if target == "" || strings.HasPrefix(target, "http://") || strings.HasPrefix(target, "https://") || strings.HasPrefix(target, "mailto:") {
					continue
				}
				filePart, fragPart, hasFrag := strings.Cut(target, "#")
				var resolved string
				if filePart == "" {
					resolved = docPath
				} else {
					resolved = filepath.Clean(filepath.Join(filepath.Dir(docPath), filePart))
				}
				if _, err := os.Stat(resolved); err != nil {
					t.Errorf("%s:%d broken link target %q (resolved %q): %v", docPath, lineNo+1, target, resolved, err)
					continue
				}
				if hasFrag && fragPart != "" {
					anchors, ok := anchorCache[resolved]
					if !ok {
						anchors, err = markdownAnchors(resolved)
						if err != nil {
							t.Errorf("%s:%d read anchors for %q: %v", docPath, lineNo+1, resolved, err)
							continue
						}
						anchorCache[resolved] = anchors
					}
					if !anchors[fragPart] {
						t.Errorf("%s:%d broken anchor #%s in %s", docPath, lineNo+1, fragPart, resolved)
					}
				}
			}
		}
	}
}

func TestIntegrationConsumerLive(t *testing.T) {
	if testing.Short() {
		t.Skip("short: skipping live consumer integration tests")
	}
	if rel := os.Getenv("GOLEAN_TEST_RELEASE"); rel != liblean.HeaderRelease {
		t.Skipf("GOLEAN_TEST_RELEASE=%s != %s", rel, liblean.HeaderRelease)
	}
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("lean toolchain not on PATH")
	}

	cmd := exec.CommandContext(t.Context(), "go", "test", "-count=1", "-v", "./...")
	cmd.Dir = filepath.Join("testdata", "consumer")
	cmd.Env = append(os.Environ(), "GOWORK=off", "CGO_ENABLED=0")
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("live consumer integration failed: %v\n%s", err, out)
	}
	for _, name := range []string{"TestConsumerLiveEndToEnd", "TestConsumerLiveNative"} {
		if !strings.Contains(string(out), "--- PASS: "+name+" (") {
			t.Fatalf("%s did not pass:\n%s", name, out)
		}
	}
}

func stripFencedCodeLines(src string) []string {
	rawLines := strings.Split(src, "\n")
	out := make([]string, len(rawLines))
	inFence := false
	for i, line := range rawLines {
		trimmed := strings.TrimSpace(line)
		if strings.HasPrefix(trimmed, "```") || strings.HasPrefix(trimmed, "~~~") {
			inFence = !inFence
			continue
		}
		if !inFence {
			out[i] = line
		}
	}
	return out
}

func markdownAnchors(path string) (map[string]bool, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	anchors := make(map[string]bool)
	counts := make(map[string]int)
	for _, line := range stripFencedCodeLines(string(raw)) {
		trimmed := strings.TrimSpace(line)
		if !strings.HasPrefix(trimmed, "#") {
			continue
		}
		title := strings.TrimSpace(strings.TrimLeft(trimmed, "#"))
		if title == "" {
			continue
		}
		slug := githubHeadingSlug(title)
		if slug == "" {
			continue
		}
		n := counts[slug]
		counts[slug] = n + 1
		if n == 0 {
			anchors[slug] = true
		} else {
			anchors[slug+"-"+strconv.Itoa(n)] = true
		}
	}
	return anchors, nil
}

func githubHeadingSlug(s string) string {
	var b strings.Builder
	for _, r := range strings.ToLower(s) {
		switch {
		case unicode.IsLetter(r) || unicode.IsDigit(r) || r == '-' || r == '_':
			b.WriteRune(r)
		case unicode.IsSpace(r):
			b.WriteByte('-')
		}
	}
	return b.String()
}
