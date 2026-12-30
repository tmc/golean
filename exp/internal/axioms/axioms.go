package axioms

import "github.com/tmc/golean/proof"

// AxiomClass classifies a Lean axiom name by trust category.
type AxiomClass = proof.AxiomClass

const (
	// AxiomCore denotes Lean's three standard kernel axioms
	// (propext, Classical.choice, Quot.sound).
	AxiomCore = proof.AxiomCore
	// AxiomSorry denotes Lean's incomplete-proof axiom (sorryAx).
	AxiomSorry = proof.AxiomSorry
	// AxiomCompiler denotes axioms that trust the Lean compiler or native
	// reduction (Lean.ofReduceBool, Lean.trustCompiler, *._native.*).
	AxiomCompiler = proof.AxiomCompiler
	// AxiomCustom denotes any user-declared or foreign axiom outside the sets above.
	AxiomCustom = proof.AxiomCustom
)

// ClassifyAxiom returns the trust category of a Lean axiom name.
func ClassifyAxiom(name string) AxiomClass {
	return proof.ClassifyAxiom(name)
}

// AxiomPolicy specifies which transitive axioms a caller accepts.
// sorryAx is unconditionally rejected regardless of policy settings.
type AxiomPolicy = proof.AxiomPolicy

// CoreAxiomPolicy returns the standard policy accepting only Lean's three
// core kernel axioms (propext, Classical.choice, Quot.sound).
func CoreAxiomPolicy() AxiomPolicy {
	return proof.CoreAxiomPolicy()
}
