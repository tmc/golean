package goleanvet_test

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/tmc/golean/exp/internal/goleanvet"
	"github.com/tmc/golean/exp/internal/vet"
)

func writeTree(t *testing.T, root string, files map[string]string) {
	t.Helper()
	for rel, content := range files {
		full := filepath.Join(root, rel)
		if err := os.MkdirAll(filepath.Dir(full), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(full, []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
	}
}

func findDiag(rep *vet.Report, rule, substr string) bool {
	for _, d := range rep.Diagnostics {
		if d.Rule == rule && (substr == "" || strings.Contains(d.Message, substr) || strings.Contains(d.Symbol, substr)) {
			return true
		}
	}
	return false
}

func TestGoLeanVetEmptyDirErrors(t *testing.T) {
	empty := t.TempDir()
	if _, err := goleanvet.Run(context.Background(), goleanvet.Options{GoDirs: []string{empty}, Fast: true}); err == nil {
		t.Fatal("expected error when 0 files are examined, got nil")
	}
}

func TestGoLeanVetBadFixedAndRenamedCases(t *testing.T) {
	t.Run("bad_original_F1_through_F8_snapshot", func(t *testing.T) {
		dir := t.TempDir()
		leanDir := filepath.Join(dir, "lean")
		goDir := filepath.Join(dir, "gobridge")

		writeTree(t, leanDir, map[string]string{
			"bridge/Bridge.lean": `
def evalBVLine (fields : List String) : String :=
  match fields with
  | [idx, "smem", args] => s!"BV\t{idx}\tMODEL_ACCEPTED\tok"
  | [idx, "cta", args] => s!"BV\t{idx}\tMODEL_ACCEPTED\tok"
  | _ => "ERR\tbad"

@[export ptxvet_eval]
def eval (req : String) : String := req

@[export secret_unlisted]
def extra (req : String) : String := req
`,
			"sub/lift/Lift.lean": `theorem t : 1 = 1 := rfl`,
		})

		writeTree(t, goDir, map[string]string{
			"bridge.go": `package main

const (
	VerdictModelAccepted = "MODEL_ACCEPTED"
	VerdictGoAccepted    = "GO_ACCEPTED"
	VerdictUnknown       = "UNKNOWN"
	VerdictFinding       = "FINDING"
)

const symName = "ptxvet_eval"

type bvTrace struct {
	kind    string
	unknown bool
}

type parsedOp struct {
	opcode string
	guard  string
}

// Unrelated struct with a read .guard must NOT mask dropped parsedOp.guard!
type unrelatedBox struct {
	guard string
}

func useOther(u unrelatedBox) bool { return u.guard != "" }

type diag struct {
	Severity string
}

func parseAndReport(s string) (parsedOp, []diag, string) {
	var ins parsedOp
	ins.guard = "@%p0"
	ins.opcode = s
	ds := []diag{{Severity: "unknown"}}
	return ins, ds, "PASS"
}

func extract(traces []bvTrace) []bvTrace {
	var out []bvTrace
	steps := 0
	for steps < 300 {
		steps++
		out = append(out, bvTrace{kind: "smem"})
	}
	return out
}

func evalBVGo(tr bvTrace) (string, string) {
	if tr.unknown {
		return "UNKNOWN", "skip"
	}
	return "PROVED", "ok"
}

func classifyVerdict(engine string, modelAcc, goAcc, unknown, finding int) string {
	switch {
	case finding > 0:
		return VerdictFinding
	case unknown > 0:
		return VerdictUnknown
	case modelAcc > 0:
		return VerdictModelAccepted
	case engine == "lean_compiled":
		return VerdictModelAccepted
	default:
		return VerdictGoAccepted
	}
}
`,
		})

		rep, err := goleanvet.Run(context.Background(), goleanvet.Options{
			LeanRoot:   leanDir,
			GoDirs:     []string{goDir},
			Subsystems: []string{"sub/lift"},
			Manifest: &goleanvet.Manifest{
				Bridges: []goleanvet.BridgeContract{{
					LeanFile: filepath.Join(leanDir, "bridge/Bridge.lean"),
					Exports:  []string{"ptxvet_eval"},
				}},
			},
			Fast: true,
		})
		if err != nil {
			t.Fatalf("Run failed: %v", err)
		}
		if rep.Examined.GoPackages != 1 || rep.Examined.GoFiles != 1 {
			t.Fatalf("unexpected examined counts: %+v", rep.Examined)
		}

		checks := []struct {
			rule   string
			substr string
		}{
			{"dead-unknown", "never assigned true"},
			{"dead-unknown", `Severity="unknown"`},
			{"dead-unknown", "steps < 300"},
			{"dead-unknown", "classifyVerdict"},
			{"dropped-fields", "parsedOp.guard"},
			{"wire-parity", "PROVED"},
			{"wire-parity", "cta"},
			{"wire-parity", "secret_unlisted"},
			{"bridge-islands", "sub/lift"},
		}
		for _, c := range checks {
			if !findDiag(rep, c.rule, c.substr) {
				t.Errorf("missing expected diagnostic (%s, %q); got:\n%v", c.rule, c.substr, rep.Diagnostics)
			}
		}
	})

	t.Run("bad_renamed_variant_still_caught", func(t *testing.T) {
		dir := t.TempDir()
		goDir := filepath.Join(dir, "pkg")
		writeTree(t, goDir, map[string]string{
			"check.go": `package checker

const (
	VerdictOK   = "GO_ACCEPTED"
	VerdictBad  = "FINDING"
	VerdictUnk  = "UNKNOWN"
)

type itemRecord struct {
	unknown bool
}

type decodedStmt struct {
	predicate string
}

type note struct {
	Kind string
}

func decode(raw string) (decodedStmt, []note, string) {
	st := decodedStmt{predicate: raw}
	ns := []note{{Kind: "unknown"}}
	return st, ns, "PASS"
}

func walkGraph() []itemRecord {
	var out []itemRecord
	depth := 0
	for depth < 128 {
		depth++
		out = append(out, itemRecord{})
	}
	return out
}

func evalItemGo(it itemRecord) string {
	if it.unknown {
		return VerdictUnk
	}
	return "PROVED"
}

func pickVerdict(acc, unk, bad int) string {
	switch {
	case bad > 0:
		return VerdictBad
	case unk > 0:
		return VerdictUnk
	case acc > 0:
		return VerdictOK
	default:
		return VerdictOK
	}
}
`,
		})

		rep, err := goleanvet.Run(context.Background(), goleanvet.Options{
			GoDirs: []string{goDir},
			Fast:   true,
		})
		if err != nil {
			t.Fatalf("Run failed: %v", err)
		}
		for _, want := range []struct{ rule, sub string }{
			{"dead-unknown", "never assigned true"},
			{"dead-unknown", `Kind="unknown"`},
			{"dead-unknown", "depth < 128"},
			{"dead-unknown", "pickVerdict"},
			{"dropped-fields", "decodedStmt.predicate"},
			{"wire-parity", "PROVED"},
		} {
			if !findDiag(rep, want.rule, want.sub) {
				t.Errorf("renamed bad variant missed (%s, %q); got:\n%v", want.rule, want.sub, rep.Diagnostics)
			}
		}
	})

	t.Run("fixed_clean_control_zero_findings", func(t *testing.T) {
		dir := t.TempDir()
		leanDir := filepath.Join(dir, "lean")
		goDir := filepath.Join(dir, "gobridge")

		writeTree(t, leanDir, map[string]string{
			"bridge/Bridge.lean": `
def evalBVLine (fields : List String) : String :=
  match fields with
  | [idx, "smem", args] => s!"BV\t{idx}\tMODEL_ACCEPTED\tok"
  | _ => "ERR\tbad"

@[export ptxvet_eval]
def eval (req : String) : String := req
`,
		})

		writeTree(t, goDir, map[string]string{
			"bridge.go": `package main

const (
	VerdictModelAccepted = "MODEL_ACCEPTED"
	VerdictGoAccepted    = "GO_ACCEPTED"
	VerdictUnknown       = "UNKNOWN"
	VerdictFinding       = "FINDING"
)

const symName = "ptxvet_eval"

type bvTrace struct {
	kind    string
	unknown bool
}

type parsedOp struct {
	opcode string
	guard  string
}

type diag struct {
	Severity string
}

func parseAndCheck(s string) (parsedOp, []diag, string) {
	var ins parsedOp
	ins.guard = "@%p0"
	ins.opcode = s
	ds := []diag{{Severity: "unknown"}}
	if ins.guard != "" {
		for _, d := range ds {
			if d.Severity == "unknown" {
				return ins, ds, "UNKNOWN"
			}
		}
	}
	return ins, ds, "PASS"
}

func extract() []bvTrace {
	var out []bvTrace
	steps := 0
	for steps < 300 {
		steps++
		out = append(out, bvTrace{kind: "smem"})
	}
	if steps >= 300 {
		out = append(out, bvTrace{kind: "smem", unknown: true})
	}
	return out
}

func evalBVGo(tr bvTrace) (string, string) {
	if tr.unknown {
		return VerdictUnknown, "skip"
	}
	return VerdictGoAccepted, "ok"
}

func classifyVerdict(modelAcc, goAcc, unknown, finding int) string {
	switch {
	case finding > 0:
		return VerdictFinding
	case unknown > 0:
		return VerdictUnknown
	case modelAcc > 0:
		return VerdictModelAccepted
	case goAcc > 0:
		return VerdictGoAccepted
	default:
		return VerdictUnknown
	}
}
`,
		})

		rep, err := goleanvet.Run(context.Background(), goleanvet.Options{
			LeanRoot: leanDir,
			GoDirs:   []string{goDir},
			Manifest: &goleanvet.Manifest{
				Bridges: []goleanvet.BridgeContract{{
					LeanFile: filepath.Join(leanDir, "bridge/Bridge.lean"),
					Exports:  []string{"ptxvet_eval"},
				}},
			},
			Fast: true,
		})
		if err != nil {
			t.Fatalf("Run failed: %v", err)
		}
		if rep.Summary.Total != 0 {
			t.Fatalf("expected 0 findings on clean control, got:\n%v", rep.Diagnostics)
		}
	})
}
