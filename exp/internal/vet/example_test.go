package vet_test

import (
	"context"
	"fmt"

	"github.com/tmc/golean/exp/internal/vet"
)

func ExampleRun() {
	check := vet.Func{
		Rule: "example-rule",
		Fn: func(ctx context.Context, t vet.Target) ([]vet.Diagnostic, error) {
			return []vet.Diagnostic{{
				Rule:     "example-rule",
				Severity: vet.SeverityWarning,
				File:     "Bridge.lean",
				Line:     12,
				Message:  "unconsumed witness",
			}}, nil
		},
	}
	rep, err := vet.Run(context.Background(), "leanvet", "fast-preview", vet.Target{}, check)
	if err != nil {
		panic(err)
	}
	rep.Examined.LeanFiles = 1
	fmt.Println(rep.Diagnostics[0].Format())
	fmt.Println(rep.FormatSummary())
	// Output:
	// Bridge.lean:12: example-rule [WARNING]: unconsumed witness
	// leanvet (fast-preview): examined lean_files=1 lean_mods=0 decls=0 go_pkgs=0 go_files=0 | 1 findings (critical=0 error=0 warning=1 info=0)
}
