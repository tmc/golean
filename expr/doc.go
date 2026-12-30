// Package expr provides a pure-Go, binder-aware AST for Lean 4 kernel
// expressions, universe levels, hierarchical names, and declarations.
//
// Expressions are represented as immutable-by-convention pointer nodes
// implementing [Expr]. Shared subexpressions form directed acyclic graphs
// (DAGs): traversal, substitution, structural equality, and hashing all
// memoize visited pointers so operations on shared Lean terms execute in
// O(V+E) time while guarding against cycles and excessive nesting depth.
package expr
