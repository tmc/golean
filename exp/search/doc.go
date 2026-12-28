// Package search provides structural Lean 4 declaration indexing,
// Loogle-style candidate retrieval, disposable-fork tactic verification, and
// Top-k retrieval evaluation.
//
// # Indexing and Structural Parsing
//
// [Build] constructs an immutable [Index] from an [leanindex.Index] snapshot
// and optional [synthesis.Record] kernel AST records. When [synthesis.Record]
// entries are available, [ParseExprShape] extracts exact head constants,
// argument heads, binder arity, and referenced constants directly from the
// kernel [synthesis.Expr] DAG; otherwise [ParseTypeShape] parses printed Lean
// type signatures cleanly.
//
// To prevent answer leakage during benchmark evaluation, call
// [Index.ExcludeTargets] or pass target names in [Query.ExcludeNames].
//
// # Retrieval and Disposable-Fork Verification
//
// [Index.Search] supports two ranking modes:
//
//   - [ModeName]: lexical matching against declaration names only.
//   - [ModeStructural]: Loogle-style matching over result head, primary head
//     constant, argument heads, local hypotheses, binder arity, and referenced
//     constants, with deterministic tie-breaking (score descending, name
//     ascending) and missing-import explanations without mutating the project.
//
// [VerifyCandidates] tests ranked hits using tactic templates on disposable
// forks of a [proofstate.Session] state, releasing every non-winning fork
// handle, recording every success and failure in a [prooftrace.Trace], and
// requiring independent verification ([proofstate.Session.VerifyReplay],
// statement identity, zero sorryAx, and [axioms.AxiomPolicy]) before scoring
// any candidate as verified.
//
// Basic usage:
//
//	sidx := search.Build(lidx, nil).ExcludeTargets("target_thm")
//	hits := sidx.Search(search.Query{
//		GoalTarget: "∀ (a b : Nat), a + b = b + a",
//		Mode:       search.ModeStructural,
//		Limit:      5,
//	})
package search
