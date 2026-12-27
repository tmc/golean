package lake

import (
	"os"
	"path/filepath"
	"testing"
)

func TestProjectMaterializeExportAndDigest(t *testing.T) {
	p := Project{
		Name:           "demo",
		Release:        "v4.29.1",
		Libraries:      []string{"Demo", "Demo.Sub"},
		DefaultTargets: []string{"Demo"},
		Files: map[string]string{
			"Demo.lean":     "import Demo.Sub\ndef x : Nat := 1\n",
			"Demo/Sub.lean": "def y : Nat := 2\n",
		},
	}
	d1, err := p.Digest()
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	d2, err := p.Materialize(dir)
	if err != nil {
		t.Fatal(err)
	}
	if d1 != d2 {
		t.Fatalf("digest mismatch: %s vs %s", d1, d2)
	}
	gotHash, err := HashFiles(dir, []string{"lean-toolchain", "lakefile.toml", "Demo.lean", "Demo/Sub.lean"})
	if err != nil {
		t.Fatal(err)
	}
	if gotHash != d1 {
		t.Fatalf("HashFiles mismatch: %s vs %s", gotHash, d1)
	}

	exportDir := filepath.Join(t.TempDir(), "bundle")
	d3, err := p.Export(exportDir)
	if err != nil {
		t.Fatal(err)
	}
	if d3 != d1 {
		t.Fatalf("export digest mismatch: %s vs %s", d3, d1)
	}
	// Exporting to an existing directory must fail.
	if _, err := p.Export(exportDir); err == nil {
		t.Fatal("Export accepted existing directory")
	}
	if _, err := os.Stat(filepath.Join(exportDir, "Demo", "Sub.lean")); err != nil {
		t.Fatalf("exported nested file missing: %v", err)
	}
}

func TestProjectValidation(t *testing.T) {
	cases := []struct {
		name string
		proj Project
	}{
		{"bad_pkg", Project{Name: "a/b", Release: "v4.29.1", Libraries: []string{"A"}}},
		{"bad_release", Project{Name: "demo", Release: "nightly", Libraries: []string{"A"}}},
		{"no_libs", Project{Name: "demo", Release: "v4.29.1"}},
		{"bad_lib", Project{Name: "demo", Release: "v4.29.1", Libraries: []string{"Bad Lib"}}},
		{"path_traversal", Project{Name: "demo", Release: "v4.29.1", Libraries: []string{"A"}, Files: map[string]string{"../evil.lean": ""}}},
		{"override_toolchain", Project{Name: "demo", Release: "v4.29.1", Libraries: []string{"A"}, Files: map[string]string{"lean-toolchain": ""}}},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := tc.proj.FilesMap(); err == nil {
				t.Fatalf("accepted invalid project %s", tc.name)
			}
		})
	}
}
