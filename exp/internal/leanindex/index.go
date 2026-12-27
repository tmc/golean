// Package leanindex records snapshots of built Lean modules.
package leanindex

import (
	"context"
	"fmt"
	"maps"
	"runtime/debug"
	"slices"

	"github.com/tmc/golean/environment"
	"github.com/tmc/golean/exp/internal/batchinspect"
	"github.com/tmc/golean/toolchain"
)

const schema = "golean.index/v1"

// Index covers all non-internal declarations in Modules.
type Index struct {
	Schema       string             `json:"schema"`
	GoLean       string             `json:"golean"`
	Toolchain    toolchain.Identity `json:"toolchain"`
	Query        string             `json:"querySHA256"`
	Build        string             `json:"buildSHA256"`
	Sources      string             `json:"sourcesSHA256"`
	Modules      []string           `json:"modules"`
	Declarations map[string]Record  `json:"declarations"`
}

// Record describes one declaration. Axioms are transitive, edges are direct.
type Record struct {
	Module        string   `json:"module"`
	File          string   `json:"file"`
	Kind          string   `json:"kind"`
	Type          string   `json:"type"`
	Statement     string   `json:"canonicalTypeHash"`
	Body          string   `json:"canonicalBodyHash,omitempty"`
	Axioms        []string `json:"axioms"`
	TypeUses      []string `json:"typeUses"`
	BodyUses      []string `json:"bodyUses"`
	Unsafe        bool     `json:"unsafe"`
	Extern        bool     `json:"extern"`
	ImplementedBy *string  `json:"implementedBy"`
}

func version() string {
	info, ok := debug.ReadBuildInfo()
	if !ok {
		return "(devel)"
	}
	v := info.Main.Version
	for _, s := range info.Settings {
		if s.Key == "vcs.revision" {
			v = s.Value
		}
		if s.Key == "vcs.modified" && s.Value == "true" {
			v += "+dirty"
		}
	}
	if v == "" {
		v = "(devel)"
	}
	return v
}

// Capture validates all requested modules together before returning any records.
func Capture(ctx context.Context, root string, modules []string) (*Index, error) {
	mods := slices.Clone(modules)
	slices.Sort(mods)
	if len(mods) == 0 || mods[0] == "" || len(slices.Compact(mods)) != len(mods) {
		return nil, fmt.Errorf("expected distinct nonempty module names")
	}
	s, err := batchinspect.Open(ctx, root, batchinspect.Options{
		Mode:              batchinspect.ModeImmutable,
		OmitUsers:         true,
		CheckStaleSources: true,
	})
	if err != nil {
		return nil, err
	}
	defer s.Close()
	type entry struct {
		module string
		ref    batchinspect.DeclRef
	}
	refs := make(map[string]entry)
	b, err := s.Do(ctx, func(tx *batchinspect.Tx) error {
		for _, m := range mods {
			names, err := tx.DiscoverNames(ctx, m)
			if err != nil {
				return err
			}
			if len(names) == 0 {
				return fmt.Errorf("%s: no declarations", m)
			}
			for _, n := range names {
				if _, ok := refs[n]; ok {
					return fmt.Errorf("duplicate declaration %q", n)
				}
				ref, err := tx.Lookup(ctx, m, n)
				if err != nil {
					return fmt.Errorf("%s: %w", n, err)
				}
				refs[n] = entry{m, ref}
			}
		}
		return nil
	})
	if err != nil {
		return nil, err
	}
	x := &Index{Schema: schema, GoLean: version(), Modules: mods, Declarations: make(map[string]Record)}
	for _, n := range slices.Sorted(maps.Keys(refs)) {
		e := refs[n]
		d, err := b.Decl(e.ref)
		if err != nil {
			return nil, err
		}
		if d.Module != e.module {
			return nil, fmt.Errorf("%s: expected module %s, got %s", n, e.module, d.Module)
		}
		file, src := b.Source(d.Module)
		x.Sources = src
		x.Toolchain = d.Provenance.Toolchain
		x.Query = d.Provenance.QuerySHA256
		x.Build = d.Provenance.BuildSHA256
		r := Record{
			Module: d.Module, File: file, Kind: d.Kind, Type: d.Type,
			Axioms: d.Axioms, TypeUses: d.TypeUses, BodyUses: d.BodyUses,
			Unsafe: d.Unsafe, Extern: d.Extern, ImplementedBy: d.ImplementedBy,
		}
		r.Statement, err = environment.CanonicalTypeHash(d.Universes, d.TypeExpr)
		if err != nil {
			return nil, fmt.Errorf("%s type: %w", n, err)
		}
		if len(d.Body) > 0 {
			r.Body, err = environment.CanonicalTypeHash(d.Universes, d.Body)
			if err != nil {
				return nil, fmt.Errorf("%s body: %w", n, err)
			}
		}
		x.Declarations[n] = r
	}
	if err := x.validate(); err != nil {
		return nil, err
	}
	return x, nil
}

// Dependencies returns constants directly used by the type or body.
func (r Record) Dependencies() []string {
	names := slices.Concat(r.TypeUses, r.BodyUses)
	slices.Sort(names)
	return slices.Compact(names)
}

// References returns direct users within the indexed modules.
func (x *Index) References(name string) []string {
	users := []string{}
	for n, r := range x.Declarations {
		if slices.Contains(r.TypeUses, name) || slices.Contains(r.BodyUses, name) {
			users = append(users, n)
		}
	}
	slices.Sort(users)
	return users
}

// ModuleDependencies lists indexed modules directly referenced by module.
// Imports without references and unindexed constants are outside this scope.
func (x *Index) ModuleDependencies(module string) ([]string, error) {
	if !slices.Contains(x.Modules, module) {
		return nil, fmt.Errorf("%s not indexed", module)
	}
	deps := map[string]bool{}
	for _, r := range x.Declarations {
		if r.Module != module {
			continue
		}
		for _, name := range r.Dependencies() {
			if d, ok := x.Declarations[name]; ok && d.Module != module {
				deps[d.Module] = true
			}
		}
	}
	return slices.Sorted(maps.Keys(deps)), nil
}
