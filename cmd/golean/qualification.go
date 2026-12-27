package main

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"maps"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strings"

	"github.com/tmc/golean/toolchain"
)

type nativeSurface struct {
	Release  string
	Revision string
	Headers  map[string]string `json:"headers_sha256"`
	Inline   struct{ Tested []string }
}

func readNativeSurface(path string) (nativeSurface, error) {
	var s nativeSurface
	data, err := os.ReadFile(path)
	if err != nil {
		return s, err
	}
	if err := json.Unmarshal(data, &s); err != nil {
		return s, fmt.Errorf("%s: %w", path, err)
	}
	if len(s.Inline.Tested) == 0 {
		return s, fmt.Errorf("%s: no inline comparisons", path)
	}
	return s, nil
}

// Check the origin of regenerated files before compiling them. A different
// release is a preview. For the same profile also require byte-for-byte agreement.
func checkCandidate(dir string, p toolchain.Profile) ([]string, error) {
	old, err := readNativeSurface("liblean/surface.json")
	if err != nil {
		return nil, err
	}
	path := filepath.Join(dir, "surface.json")
	next, err := readNativeSurface(path)
	if err != nil {
		return nil, err
	}
	if next.Release != p.Release || next.Revision != p.Revision || !maps.Equal(next.Headers, p.Headers) {
		return nil, fmt.Errorf("generated surface disagrees with %s profile", p.Release)
	}
	if old.Release == p.Release && p.Platform == "darwin-arm64" && !maps.Equal(old.Headers, p.Headers) {
		return nil, fmt.Errorf("checked-in header digests differ from %s", p.Release)
	}
	if old.Release != p.Release || !maps.Equal(old.Headers, p.Headers) {
		if err := diff("liblean/surface.json", path); err != nil {
			return nil, err
		}
		for _, name := range old.Inline.Tested {
			if !slices.Contains(next.Inline.Tested, name) {
				fmt.Printf("- inline comparison %s\n", name)
			}
		}
	} else {
		if err := compareGenerated("liblean", dir); err != nil {
			return nil, err
		}
	}
	return next.Inline.Tested, nil
}

func compareGenerated(a, b string) error {
	names := map[string]bool{}
	for _, dir := range []string{a, b} {
		entries, err := os.ReadDir(dir)
		if err != nil {
			return err
		}
		for _, e := range entries {
			name := e.Name()
			if name == "surface.json" || strings.HasSuffix(name, ".gen.go") || strings.HasSuffix(name, ".gen_test.go") {
				names[name] = true
			}
		}
	}
	for _, name := range slices.Sorted(maps.Keys(names)) {
		x, err := os.ReadFile(filepath.Join(a, name))
		if err != nil {
			return err
		}
		y, err := os.ReadFile(filepath.Join(b, name))
		if err != nil {
			return err
		}
		if !bytes.Equal(x, y) {
			return fmt.Errorf("regenerated liblean/%s differs from checkout", name)
		}
	}
	return nil
}

const modulePath = "github.com/tmc/golean"

// Require actual pass events for every expected package/test pair. A skipped
// test, an empty pattern or a lookalike line of test output cannot satisfy it.
func checkNativeTests(r io.Reader, w io.Writer, required map[string][]string) error {
	type key struct{ pkg, name string }
	pending := map[key]bool{}
	for pkg, names := range required {
		for _, name := range names {
			pending[key{pkg, name}] = true
		}
	}
	dec := json.NewDecoder(r)
	for {
		var e struct{ Action, Package, Test, Output string }
		if err := dec.Decode(&e); err == io.EOF {
			break
		} else if err != nil {
			return err
		}
		if e.Action == "output" {
			if _, err := io.WriteString(w, e.Output); err != nil {
				return err
			}
		}
		if e.Action == "pass" {
			delete(pending, key{e.Package, e.Test})
		}
	}
	var missing []string
	for k := range pending {
		missing = append(missing, k.pkg+"."+k.name)
	}
	if len(missing) > 0 {
		slices.Sort(missing)
		return fmt.Errorf("native tests did not pass: %s", strings.Join(missing, ", "))
	}
	return nil
}

// A candidate supplies explicit exclusions, never a tool path or an
// alternative identity. Check the local installation before using it.
func preview(ctx context.Context, path, libgen string) error {
	data, err := os.ReadFile(path)
	if err != nil {
		return err
	}
	var want toolchain.Profile
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&want); err != nil {
		return fmt.Errorf("read candidate: %w", err)
	}
	if dec.Decode(new(any)) != io.EOF {
		return fmt.Errorf("trailing data in %s", path)
	}
	tc, err := toolchain.Inspect(ctx, want.Release)
	if err != nil {
		return err
	}
	tc.Profile.Retire = want.Retire
	tc.Profile.Unavailable = want.Unavailable
	if !reflect.DeepEqual(tc.Profile, want) {
		return fmt.Errorf("candidate %s differs from installed %s, compare with golean add %s", path, want.Release, want.Release)
	}
	fmt.Printf("preview %s %s %s (unapproved)\n", want.Release, want.Platform, want.Revision)
	return test(ctx, tc, libgen)
}
