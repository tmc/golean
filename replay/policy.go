package replay

import (
	"context"
	"fmt"
	"slices"
)

// CheckAllowed verifies root (and workspace) using Leanchecker and, when
// theorems is non-empty, Nanoda with allowedAxioms. It unconditionally rejects
// sorryAx even if listed in allowedAxioms. If theorems is non-empty and
// nanoda_bin or lean4export is unavailable, CheckAllowed returns Status == Missing
// with an error rather than claiming Passed.
func (p Project) CheckAllowed(ctx context.Context, workspace, root string, theorems []string, allowedAxioms []string) (*Result, error) {
	if slices.Contains(allowedAxioms, "sorryAx") || slices.Contains(nanodaNames(allowedAxioms), "sorryAx") {
		res := &Result{
			Checker: "policy",
			Status:  Failed,
			Detail:  "sorryAx is unconditionally forbidden",
		}
		return res, fmt.Errorf("replay policy: %s", res.Detail)
	}
	if workspace == "" {
		workspace = p.Dir
	}
	if p.Dir == "" {
		p.Dir = workspace
	}
	if err := ctx.Err(); err != nil {
		res := &Result{Checker: "leanchecker", Status: Failed, Detail: err.Error()}
		return res, fmt.Errorf("kernel replay: %w", err)
	}

	lcRes, err := p.Leanchecker(ctx, workspace, root)
	if err != nil {
		return &lcRes, err
	}
	if len(theorems) == 0 {
		return &lcRes, nil
	}

	np := p
	if np.Dir == "" {
		np.Dir = workspace
	}
	nRes, nErr := np.Nanoda(ctx, root, theorems, allowedAxioms)
	if nErr != nil {
		return &nRes, nErr
	}
	return &nRes, nil
}
