// Package editor runs a project's pinned lake serve in an experimental
// sandbox with Open, or without confinement with OpenLake. Open restricts writes to the project, masks the user's home directory
// except for the project and toolchain, and disables network access.
//
// Use trusted projects only. The server can still read other files outside
// the home directory. Its diagnostics and goals are advisory.
package editor
