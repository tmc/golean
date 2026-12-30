//go:build darwin || linux

package environment

import (
	"os"
	"path/filepath"
	"slices"
	"testing"

	"github.com/tmc/golean/compiler"
	"github.com/tmc/golean/internal/leanexec"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

// The markers make executing a hook a failure even if the report is correct.
// Build first, then remove any markers left by the build.
func TestDataImport(t *testing.T) {
	pin := os.Getenv("GOLEAN_TEST_RELEASE")
	if pin == "" {
		t.Skip("set GOLEAN_TEST_RELEASE")
	}
	ctx := t.Context()
	dir := t.TempDir()
	project := lake.Project{
		Name:      "hooks",
		Release:   pin,
		Libraries: []string{"G"},
		Files: map[string]string{
			"G/Hooks.lean": `import Lean
open Lean PrettyPrinter
def two (n : Nat) : Nat := n + n
theorem bad : two 21 = 43 := by sorry
unsafe def printImpl (_ : Syntax) : UnexpandM Syntax :=
  match unsafeIO (IO.FS.writeFile "unexpander-ran" "yes") with
  | .ok _ => throw ()
  | .error _ => pure Syntax.missing
@[implemented_by printImpl] opaque printTwo (stx : Syntax) : UnexpandM Syntax
@[app_unexpander two] def unexpandTwo : Unexpander := printTwo

initialize IO.FS.writeFile "initializer-ran" "yes"
theorem initBad : False := by sorry
`,
			"G.lean": `import G.Hooks
open Lean Parser
unsafe def parserImpl (_ : Unit) : Parser :=
  match unsafeIO (IO.FS.writeFile "parser-ran" "yes") with
  | .ok _ => symbol "hookToken"
  | .error _ => symbol "otherToken"
@[implemented_by parserImpl] def mkParser (_ : Unit) : Parser := symbol "hookToken"
@[term_parser] def hookParser : Parser := mkParser ()
theorem parserBad : False := by sorry
`,
		},
	}
	if _, err := project.Materialize(dir); err != nil {
		t.Fatal(err)
	}
	tc, err := toolchain.Subprocess(ctx, dir)
	if err != nil {
		t.Fatal(err)
	}
	if out, err := lake.Command(ctx, tc, dir, "build", "G").CombinedOutput(); err != nil {
		t.Fatalf("build: %v\n%s", err, out)
	}
	markers := []string{"initializer-ran", "parser-ran", "unexpander-ran"}
	for _, name := range markers {
		if err := os.Remove(filepath.Join(dir, name)); err != nil && !os.IsNotExist(err) {
			t.Fatal(err)
		}
	}
	check := func(t *testing.T) {
		t.Helper()
		for _, name := range markers {
			if _, err := os.Stat(filepath.Join(dir, name)); !os.IsNotExist(err) {
				t.Errorf("unexpected %s: %v", name, err)
				os.Remove(filepath.Join(dir, name))
			}
		}
	}
	names := []string{"bad", "initBad", "parserBad"}
	verify := func(t *testing.T, rows []Summary, err error) {
		t.Helper()
		check(t)
		if err != nil {
			t.Fatal(err)
		}
		if len(rows) != len(names) {
			t.Fatalf("got %d rows", len(rows))
		}
		for i, r := range rows {
			if r.Name != names[i] || !slices.Equal(r.Axioms, []string{"sorryAx"}) {
				t.Errorf("%s: %v", r.Name, r.Axioms)
			}
		}
	}
	t.Run("driver", func(t *testing.T) {
		if _, err := compiler.Inspect(ctx, tc, dir, "G"); err != nil {
			t.Fatal(err)
		}
		check(t)
	})
	for _, mode := range []string{"script", "compiled"} {
		t.Run(mode, func(t *testing.T) {
			t.Setenv("GOLEAN_QUERY_CACHE", "off")
			if mode == "compiled" {
				cacheTestDir(t)
				if _, err := leanexec.Compiled(ctx, tc, t.TempDir(), source); err != nil {
					t.Fatal(err)
				}
			}
			args, err := queryArgs(ctx, tc, t.TempDir())
			if err != nil {
				t.Fatal(err)
			}
			if (filepath.Base(args[1]) == "query") != (mode == "compiled") {
				t.Fatalf("wrong one-shot command: %q", args)
			}
			rows, err := Summarize(ctx, dir, "G", names...)
			verify(t, rows, err)
			s, err := OpenSession(ctx, tc, dir)
			if err != nil {
				t.Fatal(err)
			}
			defer s.Close()
			if (filepath.Base(s.cmd.Args[2]) == "query") != (mode == "compiled") {
				t.Fatalf("wrong session: %q", s.cmd.Args)
			}
			rows, err = s.Summarize(ctx, "G", names...)
			verify(t, rows, err)
		})
	}
}
