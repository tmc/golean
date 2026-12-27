package leanindex

import (
	"fmt"
	"maps"
	"slices"
)

// Changes lists differences from a reviewed snapshot, including input drift
// outside the indexed declarations. Rebuilding can change the artifact hash.
func (x *Index) Changes(next *Index) []string {
	var changes []string
	check := func(ok bool, field string) {
		if !ok {
			changes = append(changes, field+" changed")
		}
	}
	check(x.Toolchain == next.Toolchain, "Lean toolchain")
	check(x.Query == next.Query, "query script")
	check(x.Build == next.Build, "built files")
	check(x.Sources == next.Sources, "sources")
	check(slices.Equal(x.Modules, next.Modules), "modules")
	for _, name := range slices.Sorted(maps.Keys(x.Declarations)) {
		old := x.Declarations[name]
		now, ok := next.Declarations[name]
		if !ok {
			changes = append(changes, name+" removed")
			continue
		}
		check(old.Module == now.Module && old.File == now.File && old.Kind == now.Kind, name+" origin or kind")
		check(old.Statement == now.Statement, name+" statement")
		check(old.Type == now.Type, name+" printed type")
		check(old.Body == now.Body, name+" body")
		if !slices.Equal(old.Axioms, now.Axioms) {
			changes = append(changes, fmt.Sprintf("%s axioms changed from %q to %q", name, old.Axioms, now.Axioms))
		}
		check(slices.Equal(old.TypeUses, now.TypeUses), name+" type dependencies")
		check(slices.Equal(old.BodyUses, now.BodyUses), name+" body dependencies")
		check(old.Unsafe == now.Unsafe && old.Extern == now.Extern && same(old.ImplementedBy, now.ImplementedBy), name+" implementation")
	}
	for _, n := range slices.Sorted(maps.Keys(next.Declarations)) {
		if _, ok := x.Declarations[n]; !ok {
			changes = append(changes, n+" added")
		}
	}
	return changes
}

func same(a, b *string) bool {
	return a == b || a != nil && b != nil && *a == *b
}
