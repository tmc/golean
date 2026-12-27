package editor

import (
	"context"
	"path/filepath"

	"github.com/tmc/golean/editor"
	"github.com/tmc/golean/toolchain"
)

// Open starts a Lake session for file. The context controls its lifetime.
// Open fails if the platform sandbox is unavailable.
func Open(ctx context.Context, file string) (*editor.Session, error) {
	return open(ctx, file, true)
}

// OpenLake starts lake serve without the sandbox used by Open.
// Use only trusted workspaces. The context controls the server lifetime.
func OpenLake(ctx context.Context, file string) (*editor.Session, error) {
	return open(ctx, file, false)
}

func open(ctx context.Context, file string, sandboxed bool) (*editor.Session, error) {
	path, err := filepath.Abs(file)
	if err != nil {
		return nil, err
	}
	dir, err := toolchain.Find(filepath.Dir(path))
	if err != nil {
		return nil, err
	}
	tc, err := toolchain.Subprocess(ctx, dir)
	if err != nil {
		return nil, err
	}
	cmd := tc.Command(ctx, "lake", "serve")
	cmd.Dir = dir
	if sandboxed {
		if err := confine(cmd, tc.Root); err != nil {
			return nil, err
		}
	}
	return editor.OpenCommand(path, cmd)
}
