// Package proofbench provides a versioned 100-obligation proof benchmark
// suite, a matched-budget 3-arm runner, and a dependency-free candidate
// verification interface for program-by-example (PBE) workflows.
//
// The benchmark suite (schema "golean.proofbench/v1") fixes a 100-obligation
// target across six roadmap families (algebraic_structural, project_lemmas,
// program_correctness, upgrade_repairs, synthesis, and negative_controls).
// Obligations backed by live local fixtures are marked "active"; remaining
// slots are explicitly marked "hold" with a HoldReason so coverage denominators
// remain honest (active/100 and hold/100). Train and held-out subfamilies are
// strictly disjoint.
//
// The 3-arm runner compares three verification architectures under matched
// budgets and deterministic seeded trial order:
//
//   - file_loop: writes a temporary Lean file and runs a fresh lean process per attempt.
//   - warm_checker: reuses a warm editor.Session and a persistent synthesis.Checker.
//   - fork_search: uses proofstate.Session disposable forks (TryMany), structural
//     search.Index with target declarations excluded, and prooftrace.Trace recording.
//
// Every counted positive proof across all arms must pass independent fresh
// Lean process replay, an independent synthesis.Checker kernel check
// (loadExts := false), axioms.AxiomPolicy enforcement, and statement identity
// verification.
//
// Basic usage:
//
//	suite := proofbench.DefaultSuite()
//	if err := suite.Validate(); err != nil {
//		log.Fatal(err)
//	}
//	cov := suite.Coverage()
//	fmt.Printf("active=%d/%d hold=%d\n", cov.Active, cov.Target, cov.Hold)
package proofbench
