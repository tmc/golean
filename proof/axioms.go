package proof

import (
	"fmt"
	"slices"
	"strings"
)

// AxiomClass classifies a Lean axiom name by trust category.
type AxiomClass string

const (
	// AxiomCore denotes Lean's three standard kernel axioms
	// (propext, Classical.choice, Quot.sound).
	AxiomCore AxiomClass = "core"
	// AxiomSorry denotes Lean's incomplete-proof axiom (sorryAx).
	AxiomSorry AxiomClass = "sorry"
	// AxiomCompiler denotes axioms that trust the Lean compiler or native
	// reduction (Lean.ofReduceBool, Lean.trustCompiler, *._native.*).
	AxiomCompiler AxiomClass = "compiler"
	// AxiomCustom denotes any user-declared or foreign axiom outside the sets above.
	AxiomCustom AxiomClass = "custom"
)

// ClassifyAxiom returns the trust category of a Lean axiom name.
func ClassifyAxiom(name string) AxiomClass {
	switch name {
	case "propext", "Classical.choice", "Quot.sound":
		return AxiomCore
	case "sorryAx":
		return AxiomSorry
	case "Lean.ofReduceBool", "Lean.trustCompiler":
		return AxiomCompiler
	default:
		if strings.Contains(name, "._native.") {
			return AxiomCompiler
		}
		return AxiomCustom
	}
}

// AxiomPolicy specifies which transitive axioms a caller accepts.
// sorryAx is unconditionally rejected regardless of policy settings.
type AxiomPolicy struct {
	// AllowCore permits propext, Classical.choice, and Quot.sound.
	AllowCore bool `json:"allowCore"`
	// AllowCompiler permits Lean.ofReduceBool, Lean.trustCompiler, and *._native.*.
	AllowCompiler bool `json:"allowCompiler"`
	// AllowCustom lists explicit custom/foreign axiom names permitted in addition
	// to core/compiler axioms. sorryAx is ignored if listed here.
	AllowCustom []string `json:"allowCustom,omitempty"`
}

// CoreAxiomPolicy returns the standard policy accepting only Lean's three
// core kernel axioms (propext, Classical.choice, Quot.sound).
func CoreAxiomPolicy() AxiomPolicy {
	return AxiomPolicy{AllowCore: true}
}

// Disallowed returns the sorted, deduplicated subset of axioms forbidden by p.
func (p AxiomPolicy) Disallowed(axioms []string) []string {
	var bad []string
	for _, ax := range axioms {
		if !p.allows(ax) && !slices.Contains(bad, ax) {
			bad = append(bad, ax)
		}
	}
	slices.Sort(bad)
	return bad
}

// Check returns nil if every axiom in axioms is permitted by p, or an error
// naming the disallowed axioms in sorted order.
func (p AxiomPolicy) Check(axioms []string) error {
	bad := p.Disallowed(axioms)
	if len(bad) == 0 {
		return nil
	}
	return fmt.Errorf("disallowed axioms: %s", strings.Join(bad, ", "))
}

func (p AxiomPolicy) allows(name string) bool {
	switch ClassifyAxiom(name) {
	case AxiomSorry:
		return false
	case AxiomCore:
		return p.AllowCore
	case AxiomCompiler:
		return p.AllowCompiler
	case AxiomCustom:
		return slices.Contains(p.AllowCustom, name)
	default:
		return false
	}
}
