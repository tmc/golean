// Package editor checks successive in-memory versions of a Lean file
// using the Lean language server. Diagnostics are advisory. Rebuild
// dependencies before starting a session. Use a clean build for evidence.
//
// Sessions suit small projects. Each check hashes sources, Lean module
// artifacts and traces under the project root before and after the edit.
// Reopen after changing external packages, symlinked directories or plugins.
package editor
