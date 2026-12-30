// Package proof provides trusted Lean 4 interactive elaboration,
// kernel/Meta expression evaluation, isolated copy-on-write environment
// branches, saved tactic checkpoints, verified lemma retrieval, and
// independent kernel replay under explicit axiom policies.
//
// Trust boundary:
//
//   - Elaboration ([Session.Root], [Env.Elaborate], [Env.CheckProof], [Env.CheckProofs],
//     [Env.DefineTheorem], [Env.StartGoal], [Env.Try], and [ModeMeta]) runs in
//     an imported project environment with loadExts := true, where project
//     macros and initializers execute with process permissions. Only open trusted
//     local workspaces.
//   - Independent verification ([Session.VerifyReplay], [ReplayScript],
//     [Env.CheckDecl], [Env.AddDecl]) checks closed kernel expressions via a
//     separate loadExts := false kernel worker, fresh Lean process script
//     compilation, statement canonical-hash verification, and [AxiomPolicy]
//     enforcement (unconditionally rejecting sorryAx).
package proof
