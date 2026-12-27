// Command leancorpus exports built Lean modules or checks JSON conjectures.
package main

import (
	"context"
	"encoding/json"
	"flag"
	"fmt"
	"io"
	"os"
	"os/signal"
	"path/filepath"

	"github.com/tmc/golean/exp/synthesis"
)

func main() {
	root := flag.String("root", ".", "trusted built Lake project")
	out := flag.String("out", "", "replace a .jsonl file on success (default stdout)")
	types := flag.Bool("types-only", false, "omit bodies")
	internal := flag.Bool("internal", false, "include internal declarations")
	check := flag.Bool("check", false, "check a JSON array of candidates from stdin")
	serve := flag.Bool("serve", false, "check successive JSON arrays from stdin in a single environment")
	flag.Parse()
	ctx, cancel := signal.NotifyContext(context.Background(), os.Interrupt)
	defer cancel()
	opts := synthesis.Options{Modules: flag.Args(), TypesOnly: *types, Internal: *internal}
	var err error
	if *check || *serve {
		if *types || *internal || *out != "" || (*check && *serve) {
			err = fmt.Errorf("use -check or -serve without export flags")
		} else {
			err = checkAll(ctx, *root, opts.Modules, *serve, os.Stdin, os.Stdout)
		}
	} else if *out == "" {
		err = synthesis.Export(ctx, *root, opts, os.Stdout)
	} else {
		err = save(ctx, *root, opts, *out)
	}
	if err != nil {
		fmt.Fprintln(os.Stderr, "leancorpus:", err)
		os.Exit(1)
	}
}

func checkAll(ctx context.Context, root string, modules []string, serve bool, in io.Reader, out io.Writer) error {
	d := json.NewDecoder(in)
	d.DisallowUnknownFields()
	enc := json.NewEncoder(out)
	var c *synthesis.Checker
	for {
		var cs []synthesis.Candidate
		if err := d.Decode(&cs); err != nil {
			if err == io.EOF && serve {
				return nil
			}
			return err
		}
		if !serve && d.Decode(new(any)) != io.EOF {
			return fmt.Errorf("expected one candidate array")
		}
		if c == nil {
			var err error
			c, err = synthesis.Open(ctx, root, modules)
			if err != nil {
				return err
			}
			defer c.Close()
		}
		rs, p, err := c.Check(ctx, cs)
		if err != nil {
			return err
		}
		if err := enc.Encode(struct {
			Provenance synthesis.Provenance `json:"provenance"`
			Results    []synthesis.Result   `json:"results"`
		}{p, rs}); err != nil {
			return err
		}
		if serve {
			continue
		}
		for i, r := range rs {
			if r.Status != "proposition" && r.Status != "proved" {
				return fmt.Errorf("candidate %d: %s", i, r.Status)
			}
		}
		return nil
	}
}

func save(ctx context.Context, root string, opts synthesis.Options, path string) error {
	if filepath.Ext(path) != ".jsonl" {
		return fmt.Errorf("expected .jsonl output")
	}
	f, err := os.CreateTemp(filepath.Dir(path), ".corpus-*")
	if err != nil {
		return err
	}
	defer os.Remove(f.Name())
	if err := synthesis.Export(ctx, root, opts, f); err != nil {
		f.Close()
		return err
	}
	if err := f.Close(); err != nil {
		return err
	}
	return os.Rename(f.Name(), path)
}
