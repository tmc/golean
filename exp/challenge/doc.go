// Package challenge provides refutation, counterexample, non-vacuity, and
// paired clean-control vs. seeded-defect evaluation primitives for GoLean
// proof tools.
//
// The package has zero external dependencies so it can be shared directly by
// exp/fuzztape, exp/cmd/golean-mcp, and exp/proofbench without modifying the
// root module dependencies.
//
// # Soundness Contract
//
// Evaluators distinguish four outcomes using [Status]:
//
//   - [StatusPassed]: the checked obligation or control held across the
//     checked domain (with non-vacuity evidence where applicable).
//   - [StatusRefuted]: a concrete [Witness] (countermodel, counterexample,
//     distinguishing suffix, vacuous guard report, or kernel policy rejection)
//     falsified the claim.
//   - [StatusInconclusive]: evaluation did not reach a verdict because of a
//     deadline ([FailureTimeout]) or an evaluator/input error
//     ([FailureEvalError]). Timeouts and evaluator errors never return
//     [StatusRefuted] and never return [StatusPassed].
//   - [StatusError]: an internal invariant violation in a test harness or
//     caller assertion.
//
// # Paired Controls
//
// [RunPairedControls] executes deterministic clean-control vs. seeded-defect
// pairs covering missing premises, vacuous guards, wrong operator mappings,
// stale worker results, sorry proofs, predictive distinguishing suffixes, and
// finite equality-table mutations. [VerifyTimeoutInconclusive] verifies that
// context timeouts always produce [StatusInconclusive] with [FailureTimeout].
//
// Basic usage:
//
//	results := challenge.RunPairedControls(ctx)
//	for _, pair := range results {
//		if !pair.Passed {
//			return fmt.Errorf("control %s failed", pair.ControlName)
//		}
//	}
package challenge
