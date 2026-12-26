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
	if err := confine(cmd, tc.Root); err != nil {
		return nil, err
	}
	return editor.OpenCommand(path, cmd)
}
