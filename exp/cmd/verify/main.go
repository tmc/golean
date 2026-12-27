// Command verify compares a freshly inspected Lake project with a reviewed snapshot.
package main

import (
	"context"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"

	"github.com/tmc/golean/exp/internal/leanindex"
)

func main() {
	root := flag.String("root", ".", "trusted built Lake project")
	file := flag.String("manifest", "golean.json", "reviewed snapshot relative to root")
	update := flag.Bool("update", false, "write a new baseline for review")
	diff := flag.String("diff", "", "use the manifest at this Git revision")
	flag.Parse()
	if err := run(*root, *file, *update, *diff, flag.Args()); err != nil {
		fmt.Fprintln(os.Stderr, "verify:", err)
		os.Exit(1)
	}
}

func baseline(root, file, rev string) (*leanindex.Index, error) {
	var b []byte
	var err error
	if rev == "" {
		b, err = os.ReadFile(filepath.Join(root, file))
	} else {
		cmd := exec.Command("git", "rev-parse", "--verify", "--end-of-options", rev+"^{commit}")
		cmd.Dir = root
		id, e := cmd.Output()
		if e != nil {
			return nil, fmt.Errorf("resolve %q: %w", rev, e)
		}
		cmd = exec.Command("git", "show", strings.TrimSpace(string(id))+":./"+filepath.ToSlash(filepath.Clean(file)))
		cmd.Dir = root
		b, err = cmd.Output()
	}
	if err != nil {
		return nil, fmt.Errorf("read %s: %w", file, err)
	}
	return leanindex.Decode(b)
}

func run(root, file string, update bool, rev string, modules []string) error {
	if !filepath.IsLocal(file) || filepath.Ext(file) != ".json" {
		return fmt.Errorf("expected local .json manifest path")
	}
	if update && rev != "" || !update && len(modules) > 0 {
		return fmt.Errorf("usage: verify [-diff rev] or verify -update [modules...]")
	}
	var old *leanindex.Index
	if len(modules) == 0 {
		var err error
		old, err = baseline(root, file, rev)
		if err != nil {
			return err
		}
		modules = old.Modules
	}
	now, err := leanindex.Capture(context.Background(), root, modules)
	if err != nil {
		return err
	}
	for n, r := range now.Declarations {
		if slices.Contains(r.Axioms, "sorryAx") {
			return fmt.Errorf("%s depends on sorryAx", n)
		}
	}
	if update {
		if err := now.Save(filepath.Join(root, file)); err != nil {
			return err
		}
		fmt.Printf("wrote %s for review (%d declarations)\n", file, len(now.Declarations))
		return nil
	}
	if changes := old.Changes(now); len(changes) != 0 {
		return fmt.Errorf("%s", strings.Join(changes, "\n"))
	}
	fmt.Printf("matched %d declarations across %d modules (%s)\n", len(now.Declarations), len(now.Modules), now.Toolchain.Release)
	return nil
}
