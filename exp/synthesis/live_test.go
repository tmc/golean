package synthesis

import (
	"bytes"
	"encoding/json"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/tmc/golean/internal/leanexec"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

func constant(name string) Expr {
	n := Node{Kind: "const"}
	for _, part := range strings.Split(name, ".") {
		n.Name = append(n.Name, Component{Text: part})
	}
	return Expr{n}
}

func TestCorpusRoundTrip(t *testing.T) {
	release := os.Getenv("GOLEAN_TEST_RELEASE")
	if release == "" {
		t.Skip("set GOLEAN_TEST_RELEASE to an installed release")
	}
	ctx := t.Context()
	root := t.TempDir()
	files := map[string]string{
		"lean-toolchain": "leanprover/lean4:" + release + "\n",
		"lakefile.toml":  "name = \"demo\"\n[[lean_lib]]\nname = \"Base\"\n[[lean_lib]]\nname = \"Demo\"\n",
		"Base.lean": `axiom baseFact : True
theorem missing : False := by sorry
def «a b» (s : String) := s
`,
		"Demo.lean": `import Base
initialize IO.FS.writeFile "initializer-ran" "yes"
theorem polymorphic {α : Type u} (x : α) : x = x := rfl
theorem relies : True := baseFact
theorem bad : False := missing
def identity {β : Type v} (y : β) := let z := y; z
def useQuoted := «a b» "hello"
`,
	}
	for file, text := range files {
		if err := os.WriteFile(filepath.Join(root, file), []byte(text), 0600); err != nil {
			t.Fatal(err)
		}
	}
	tc, err := toolchain.Subprocess(ctx, root)
	if err != nil {
		t.Fatal(err)
	}
	if res, err := lake.Build(ctx, tc, root, lake.BuildOptions{}, "Demo"); err != nil {
		t.Fatalf("build: %v %+v", err, res)
	}
	marker := filepath.Join(root, "initializer-ran")
	if err := os.Remove(marker); err != nil && !os.IsNotExist(err) {
		t.Fatal(err)
	}
	t.Setenv("GOLEAN_QUERY_CACHE", "off")
	var b bytes.Buffer
	if err := Export(ctx, root, Options{}, &b); err != nil {
		t.Fatal(err)
	}
	if runtime.GOOS == "darwin" || runtime.GOOS == "linux" {
		useCompiled(t, tc, source)
		var compiled bytes.Buffer
		if err := Export(ctx, root, Options{}, &compiled); err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(b.Bytes(), compiled.Bytes()) {
			t.Fatal("compiled export differs from script")
		}
	}
	rows := map[string]Record{}
	dec := json.NewDecoder(&b)
	for dec.More() {
		var r Record
		if err := dec.Decode(&r); err != nil {
			t.Fatal(err)
		}
		if r.Provenance.Toolchain.Release != release || r.StatementID == "" || r.ID == "" || r.Provenance.Build == "" {
			t.Fatalf("missing identity %s", r.Name)
		}
		rows[r.Name] = r
	}
	for _, name := range []string{"baseFact", "missing", "polymorphic", "relies", "bad", "identity", "useQuoted"} {
		if _, ok := rows[name]; !ok {
			t.Fatalf("missing %s", name)
		}
	}
	poly := rows["polymorphic"]
	if poly.BodyStatus != "present" || len(poly.Body) == 0 || poly.BodyID == "" || rows["baseFact"].BodyStatus != "unavailable" {
		t.Fatal("lost body availability")
	}
	// The matrix runs this same golden declaration on all supported releases.
	if poly.ID != "228bac008e0470602884f4ffe160dd9d6e05d411857dcd05c2f106f87b779c18" ||
		poly.StatementID != "c788a363cc1e0d60bfb3e1d21a9deae284bdc9cc337dadb647eb916c20c5fafd" ||
		poly.BodyID != "3c19acc82d019d57972cae28491e8d7e7e7dd66c696c20f5256c6c6739b03eef" {
		t.Fatalf("polymorphic identity changed: %s %s %s", poly.ID, poly.StatementID, poly.BodyID)
	}
	c, err := Open(ctx, root, []string{"Demo"})
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	a := rows["relies"]
	bad := rows["bad"]
	cs := []Candidate{
		{len(poly.Universes), poly.Statement, poly.Body},
		{0, a.Statement, a.Body},
		{0, bad.Statement, bad.Body},
		{0, constant("False"), nil},
		{0, constant("False"), constant("True.intro")},
		{0, constant("Nat"), nil},
		{0, constant("MissingConstant"), nil},
		{0, constant("True"), constant("True.intro")},
	}
	rs, p, err := c.Check(ctx, cs)
	if err != nil {
		t.Fatal(err)
	}
	if p != poly.Provenance {
		t.Fatal("changed inputs")
	}
	for i, want := range []string{"proved", "proved", "sorry", "proposition", "invalid_proof", "not_proposition", "ill_typed", "proved"} {
		if rs[i].Status != want {
			t.Errorf("case %d: got %+v want %s", i, rs[i], want)
		}
	}
	if !slices.Contains(rs[1].Axioms, "baseFact") || !slices.Contains(rs[2].Axioms, "sorryAx") {
		t.Fatal(rs)
	}
	if rs, _, err := c.Check(ctx, cs[:1]); err != nil || rs[0].Status != "proved" {
		t.Fatalf("reuse: %v %+v", err, rs)
	}
	if _, err := os.Stat(marker); !os.IsNotExist(err) {
		t.Fatalf("project initializer ran: %v", err)
	}
	if err := os.WriteFile(filepath.Join(root, "New.lean"), []byte("def edit := 1"), 0600); err != nil {
		t.Fatal(err)
	}
	if rs, _, err := c.Check(ctx, cs[:1]); err == nil || rs != nil {
		t.Fatal("accepted stale environment")
	}
}

// useCompiled requires a genuine compilation in an empty cache so a script
// fallback cannot pass the comparison by running the script twice.
func useCompiled(t *testing.T, tc toolchain.Toolchain, src []byte) {
	t.Helper()
	dir, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOLEAN_QUERY_CACHE", filepath.Join(dir, "cache"))
	if _, err := leanexec.Compiled(t.Context(), tc, t.TempDir(), src); err != nil {
		t.Fatal(err)
	}
}
