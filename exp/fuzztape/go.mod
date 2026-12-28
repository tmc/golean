module github.com/tmc/golean/exp/fuzztape

go 1.26

require (
	github.com/tmc/fuzztape v0.6.0
	github.com/tmc/golean v0.0.0
)

replace github.com/tmc/golean => ../..

replace github.com/tmc/fuzztape => ../../../fuzztape
