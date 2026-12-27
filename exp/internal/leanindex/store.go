package leanindex

import (
	"bytes"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
)

func hash(s string) bool {
	_, err := hex.DecodeString(s)
	return len(s) == 64 && err == nil
}

func (x *Index) validate() error {
	if x.Schema != schema || x.GoLean == "" || x.Toolchain.Release == "" || x.Toolchain.Revision == "" ||
		!hash(x.Toolchain.Digest) || !hash(x.Sources) || !hash(x.Query) || !hash(x.Build) {
		return fmt.Errorf("invalid index schema or missing provenance")
	}
	seen := map[string]bool{}
	for _, m := range x.Modules {
		if _, ok := seen[m]; ok || m == "" {
			return fmt.Errorf("invalid module %q", m)
		}
		seen[m] = false
	}
	if len(seen) == 0 || !slices.IsSorted(x.Modules) {
		return fmt.Errorf("expected sorted module list")
	}
	for n, r := range x.Declarations {
		_, ok := seen[r.Module]
		if !ok || n == "" || r.File == "" || r.Kind == "" || r.Type == "" ||
			!hash(r.Statement) || r.Axioms == nil || r.TypeUses == nil || r.BodyUses == nil {
			return fmt.Errorf("%s: incomplete declaration or missing local source for %s", n, r.Module)
		}
		if (r.Kind == "def" || r.Body != "") && !hash(r.Body) {
			return fmt.Errorf("%s: missing or invalid definition hash", n)
		}
		seen[r.Module] = true
	}
	for m, ok := range seen {
		if !ok {
			return fmt.Errorf("%s: empty module", m)
		}
	}
	return nil
}

// Decode reads exactly one saved snapshot.
func Decode(b []byte) (*Index, error) {
	d := json.NewDecoder(bytes.NewReader(b))
	d.DisallowUnknownFields()
	var x Index
	if err := d.Decode(&x); err != nil {
		return nil, err
	}
	if d.Decode(new(any)) != io.EOF {
		return nil, fmt.Errorf("trailing data in index")
	}
	if err := x.validate(); err != nil {
		return nil, err
	}
	return &x, nil
}

// Save replaces path only after writing the complete snapshot.
func (x *Index) Save(path string) error {
	if err := x.validate(); err != nil {
		return err
	}
	f, err := os.CreateTemp(filepath.Dir(path), ".leanindex-")
	if err != nil {
		return err
	}
	defer os.Remove(f.Name())
	enc := json.NewEncoder(f)
	enc.SetIndent("", "  ")
	if err := enc.Encode(x); err != nil {
		f.Close()
		return err
	}
	if err := f.Close(); err != nil {
		return err
	}
	return os.Rename(f.Name(), path)
}
