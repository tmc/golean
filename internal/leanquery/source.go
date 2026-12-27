// Package leanquery supplies the common prelude for Lean inspection scripts.
package leanquery

import _ "embed"

// Prelude includes the Lean import and dependency walk used by both drivers.
//
//go:embed prelude.lean
var Prelude string
