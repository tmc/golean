// Command leanindex builds or queries a saved Lean declaration index.
package main

import (
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"path/filepath"

	"github.com/tmc/golean/exp/internal/leanindex"
)

func main() {
	root := flag.String("root", ".", "built Lake project")
	path := flag.String("index", "leanindex.json", "snapshot file")
	flag.Parse()
	if err := run(*root, *path, flag.Args()); err != nil {
		fmt.Fprintln(os.Stderr, "leanindex:", err)
		os.Exit(1)
	}
}

func run(root, path string, args []string) error {
	if len(args) > 1 && args[0] == "build" {
		if filepath.Ext(path) != ".json" {
			return fmt.Errorf("expected .json output file")
		}
		x, err := leanindex.Capture(context.Background(), root, args[1:])
		if err != nil {
			return err
		}
		if err := x.Save(path); err != nil {
			return err
		}
		fmt.Printf("%d declarations in %d modules\n", len(x.Declarations), len(x.Modules))
		return nil
	}
	if len(args) != 2 {
		return fmt.Errorf("usage: leanindex [flags] build module ... | lookup|deps|refs name | modules module")
	}
	b, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	x, err := leanindex.Decode(b)
	if err != nil {
		return err
	}
	op, n := args[0], args[1]
	enc := json.NewEncoder(os.Stdout)
	if op == "modules" {
		names, err := x.ModuleDependencies(n)
		if err != nil {
			return err
		}
		return enc.Encode(names)
	}
	if op == "refs" {
		return enc.Encode(x.References(n))
	}
	r, ok := x.Declarations[n]
	if !ok {
		return fmt.Errorf("%s not indexed", n)
	}
	switch op {
	case "lookup":
		return enc.Encode(r)
	case "deps":
		return enc.Encode(r.Dependencies())
	}
	return fmt.Errorf("unknown operation %q", op)
}
