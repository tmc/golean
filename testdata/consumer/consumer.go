// Package consumer exercises GoLean's public v1-track packages from an
// external Go module without importing internal/ or exp/ packages.
package consumer

import (
	"github.com/tmc/golean"
	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/editor"
	"github.com/tmc/golean/environment"
	"github.com/tmc/golean/expr"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/liblean"
	"github.com/tmc/golean/proof"
	"github.com/tmc/golean/replay"
	"github.com/tmc/golean/toolchain"
	"github.com/tmc/golean/worker"
)

// PublicSurface verifies at compile time that all public v1-track packages
// and representative types are accessible to an external module.
type PublicSurface struct {
	Object   lean.Object
	Closure  *lean.Closure
	Callback *lean.Callback
	Expr     expr.Expr
	EnvDecl  *environment.Declaration
	EdReport editor.Report
	Policy   proof.AxiomPolicy
	Replay   replay.Project
	LakeOpts lake.BuildOptions
	TC       toolchain.Toolchain
	Worker   worker.Result
	Record   compiler.Record
	Header   string
}

// DefaultPolicy returns GoLean's standard core axiom policy for external consumers.
func DefaultPolicy() proof.AxiomPolicy {
	_ = liblean.HeaderRelease
	return proof.CoreAxiomPolicy()
}
