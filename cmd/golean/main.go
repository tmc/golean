// Command golean checks, compares and tests local Lean releases.
package main

import (
	"bytes"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"

	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/environment"
	"github.com/tmc/golean/internal/bind"
	"github.com/tmc/golean/toolchain"
)

const usage = `usage: golean doctor [dir] [native]
       golean bind dir module package
       golean query dir module [declaration]
       golean summary dir module declaration...
       golean inspect module [dir]
       golean check [v4.x.y]
       golean add v4.x.y
       golean diff old/surface.json new/surface.json
       golean exec v4.x.y command [args...]
       golean preview candidate.json /path/to/libgen
       golean test v4.x.y /path/to/libgen
       golean qualify [-releases list] [-native] [-json] [-dir path]`

func main() {
	if err := run(context.Background(), os.Args[1:]); err != nil {
		fmt.Fprintln(os.Stderr, "golean:", err)
		os.Exit(1)
	}
}

func run(ctx context.Context, args []string) error {
	if len(args) == 4 && args[0] == "bind" {
		tc, err := toolchain.Project(ctx, args[1])
		if err != nil {
			return err
		}
		record, err := compiler.Inspect(ctx, tc, args[1], args[2])
		if err != nil {
			return err
		}
		source, err := bind.Generate(args[3], record)
		if err != nil {
			return err
		}
		_, err = os.Stdout.Write(source)
		return err
	}
	if len(args) >= 4 && args[0] == "summary" {
		rows, err := environment.Summarize(ctx, args[1], args[2], args[3:]...)
		if err != nil {
			return err
		}
		return json.NewEncoder(os.Stdout).Encode(rows)
	}
	if (len(args) == 3 || len(args) == 4) && args[0] == "query" {
		var result any
		var err error
		if len(args) == 3 {
			result, err = environment.List(ctx, args[1], args[2])
		} else {
			result, err = environment.Lookup(ctx, args[1], args[2], args[3])
		}
		if err != nil {
			return err
		}
		return json.NewEncoder(os.Stdout).Encode(result)
	}
	if len(args) >= 2 && len(args) <= 3 && args[0] == "inspect" {
		dir := "."
		if len(args) == 3 {
			dir = args[2]
		}
		root, err := toolchain.Find(dir)
		if err != nil {
			return err
		}
		// Preserve header metadata where available. A mismatched profile is fatal.
		tc, err := toolchain.Project(ctx, root)
		if errors.Is(err, toolchain.ErrNoProfile) {
			tc, err = toolchain.Subprocess(ctx, root)
		}
		if err != nil {
			return err
		}
		r, err := compiler.Inspect(ctx, tc, root, args[1])
		if err != nil {
			return err
		}
		if _, err := r.Decode(); err != nil {
			return err
		}
		return json.NewEncoder(os.Stdout).Encode(r)
	}
	if len(args) > 0 && args[0] == "doctor" {
		return doctor(ctx, args[1:])
	}
	if len(args) > 0 && args[0] == "qualify" {
		return runQualify(args[1:], os.Stdout, os.Stderr)
	}
	if len(args) == 1 && args[0] == "check" {
		t, err := toolchain.Project(ctx, ".")
		if err != nil {
			return err
		}
		fmt.Println(t.Profile.Release, t.Profile.Revision)
		return nil
	}
	if len(args) < 2 {
		return errors.New(usage)
	}
	name, label := args[0], args[1]
	switch name {
	case "preview":
		if len(args) != 3 {
			return errors.New(usage)
		}
		return preview(ctx, label, args[2])
	case "add":
		if len(args) != 2 {
			return errors.New(usage)
		}
		t, err := toolchain.Inspect(ctx, label)
		if err != nil {
			return err
		}
		enc := json.NewEncoder(os.Stdout)
		enc.SetIndent("", "  ")
		return enc.Encode(t.Profile)
	case "diff":
		if len(args) != 3 {
			return errors.New(usage)
		}
		return diff(args[1], args[2])
	}
	t, err := toolchain.Open(ctx, label)
	if err != nil {
		return err
	}
	switch {
	case name == "check" && len(args) == 2:
		fmt.Println(label, t.Profile.Revision)
		return nil
	case name == "exec" && len(args) >= 3:
		// exec.Command resolves names before cmd.Env takes effect.
		// Prefer bundled tools, and always use the selected Lean.
		tool := args[2]
		cmd := t.Command(ctx, tool, args[3:]...)
		if _, err := t.ToolPath(tool); err != nil && !slices.Contains([]string{"lean", "lake", "leanc"}, tool) {
			env := cmd.Env
			cmd = exec.CommandContext(ctx, tool, args[3:]...)
			cmd.Env = env
		}
		cmd.Stdout, cmd.Stderr, cmd.Stdin = os.Stdout, os.Stderr, os.Stdin
		return cmd.Run()
	case name == "test" && len(args) == 3:
		return test(ctx, t, args[2])
	}
	return errors.New(usage)
}

func test(ctx context.Context, t toolchain.Toolchain, libgen string) error {
	tmp, err := os.MkdirTemp("", "golean-*")
	if err != nil {
		return err
	}
	defer os.RemoveAll(tmp)
	src := os.DirFS(".")
	for _, entry := range []string{"go.mod", "go.sum", "testdata", "liblean"} {
		if _, err := fs.Stat(src, entry); err != nil {
			return fmt.Errorf("run test from the golean root: %w", err)
		}
	}
	err = fs.WalkDir(src, ".", func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			if path == "." {
				return nil
			}
			if path != "testdata" && path != "liblean" {
				return fs.SkipDir
			}
			return os.Mkdir(filepath.Join(tmp, path), 0700)
		}
		if !d.Type().IsRegular() {
			return nil
		}
		if strings.HasPrefix(path, "liblean/") && path != "liblean/inline_test.go" && path != "liblean/symbols_test.go" {
			return nil
		}
		if !strings.Contains(path, "/") && !strings.HasSuffix(path, ".go") && path != "go.mod" && path != "go.sum" {
			return nil
		}
		b, err := fs.ReadFile(src, path)
		if err != nil {
			return err
		}
		return os.WriteFile(filepath.Join(tmp, path), b, 0600)
	})
	if err != nil {
		return err
	}
	b, err := json.Marshal(t.Profile)
	if err != nil {
		return err
	}
	profile := filepath.Join(tmp, "profile.json")
	if err := os.WriteFile(profile, b, 0600); err != nil {
		return err
	}
	gen := []string{"run", "-mod=readonly", "./cmd/gen-lean", "-include", filepath.Join(t.Root, "include"), "-profile", profile, "-output", filepath.Join(tmp, "liblean")}
	for _, args := range [][]string{gen, append(gen, "-check")} {
		cmd := exec.CommandContext(ctx, "go", args...)
		cmd.Dir = libgen
		cmd.Stdout = os.Stdout
		cmd.Stderr = os.Stderr
		cmd.Env = append(os.Environ(), "GOWORK=off")
		if err := cmd.Run(); err != nil {
			return err
		}
	}
	inline, err := checkCandidate(filepath.Join(tmp, "liblean"), t.Profile)
	if err != nil {
		return err
	}
	rootTests := strings.Fields("TestIncHeader TestVersion TestPlatformTarget TestCheckVersion TestScalars TestString TestOwnedArgument TestConstructor TestIOResult TestLayout")
	libTests := strings.Fields("TestSymbols TestInline TestImportDoesNotLoad TestHasUnknownSymbol TestCheckLibSymUnknown TestLoadConflict TestSymbolErrorCause TestBindFailuresReportsUnbound TestLibraryConflictImplicit")
	tests := strings.Join(slices.Concat(rootTests, libTests), "|")
	for _, name := range inline {
		libTests = append(libTests, "TestInline/"+name)
	}
	cmd := exec.CommandContext(ctx, "go", "test", "-mod=readonly", "-count=1", "-json", "-run", "^("+tests+")$", ".", "./liblean")
	cmd.Dir = tmp
	cmd.Env = append(t.Command(ctx, "lean").Env, "GOWORK=off", "CGO_ENABLED=0", "GOLEAN_UNAVAILABLE="+strings.Join(t.Profile.Unavailable, ","))
	cmd.Stderr = os.Stderr
	out, runErr := cmd.Output()
	err = checkNativeTests(bytes.NewReader(out), os.Stdout, map[string][]string{modulePath: rootTests, modulePath + "/liblean": libTests})
	if runErr != nil {
		return runErr
	}
	if err == nil {
		fmt.Printf("%s: %d inline comparisons passed\n", t.Profile.Release, len(inline))
	}
	return err
}

func diff(a, b string) error {
	read := func(file string) (map[string]string, error) {
		data, err := os.ReadFile(file)
		if err != nil {
			return nil, err
		}
		var s struct {
			Declarations []struct {
				Name, ReturnType string
				Params           []struct{ Type string }
			} `json:"c_declarations"`
			Bound  []string
			Inline struct {
				Translated []string
				Skipped    map[string]string
			}
		}
		if err := json.Unmarshal(data, &s); err != nil {
			return nil, err
		}
		if len(s.Declarations) == 0 {
			return nil, fmt.Errorf("no declarations in %s", file)
		}
		m := make(map[string]string)
		for _, d := range s.Declarations {
			var types []string
			for _, p := range d.Params {
				types = append(types, p.Type)
			}
			m[d.Name] = fmt.Sprintf("%s(%s) bound=%t", d.ReturnType, strings.Join(types, ", "), slices.Contains(s.Bound, d.Name))
		}
		for _, name := range s.Inline.Translated {
			m[name] = "inline"
		}
		for name, why := range s.Inline.Skipped {
			m[name] = "inline skipped: " + why
		}
		return m, nil
	}
	old, err := read(a)
	if err != nil {
		return err
	}
	next, err := read(b)
	if err != nil {
		return err
	}
	var lines []string
	for n, x := range old {
		if y, ok := next[n]; !ok {
			lines = append(lines, "- "+n+" "+x)
		} else if x != y {
			lines = append(lines, "~ "+n+" "+x+" -> "+y)
		}
	}
	for n, y := range next {
		if _, ok := old[n]; !ok {
			lines = append(lines, "+ "+n+" "+y)
		}
	}
	slices.Sort(lines)
	for _, line := range lines {
		fmt.Println(line)
	}
	return nil
}
