package goleanvet_test

import (
	"github.com/tmc/golean/exp/internal/goleanvet"
	"path/filepath"
	"testing"
)

func TestFieldIdentity(t *testing.T) {
	for _, tt := range []struct {
		name, body string
		want       int
	}{
		{"writes", `type A struct{Unknown bool};func reset(a *A){a.Unknown=false}`, 0},
		{"independent", `type A struct{Unknown bool}
type B struct{Unknown bool}
func read(a A)bool{return a.Unknown}
var b=B{Unknown:true}
type Instr struct{guard bool}
type Other struct{guard bool}
func parse()Instr{return Instr{guard:true}}
func readOther(o Other)bool{return o.guard}`, 2},
		{"guarded", `func verdict(n,fail int)string{if n==0{return "UNKNOWN"};switch {case fail>0:return "FAIL";default:return "PASS"}}`, 0},
		{"dynamic", `type Address struct{hasDyn bool}
func scan(xs []Address){for _,x:=range xs{if x.hasDyn{continue};println(1)}}`, 1},
		{"logging", `func walk(){steps:=0;for steps<64{steps++};println(steps)}`, 1},
		{"width", `type Addr struct{offset int}
func disjoint(a,b Addr,width int)bool{return a.offset!=b.offset}`, 1},
	} {
		t.Run(tt.name, func(t *testing.T) {
			d := t.TempDir()
			writeTree(t, d, map[string]string{"a.go": "package probe\n" + tt.body})
			r, e := goleanvet.Run(t.Context(), goleanvet.Options{GoDirs: []string{d}})
			if e != nil {
				t.Fatal(e)
			}
			if len(r.Diagnostics) != tt.want {
				t.Errorf("got %+v, want %d", r.Diagnostics, tt.want)
			}
		})
	}
}
func TestProtocol(t *testing.T) {
	for _, tag := range []string{"A", "B"} {
		d := t.TempDir()
		writeTree(t, d, map[string]string{"Demo.lean": `-- @[export fake]
@[export readTag] def readTag (xs : List String) : String :=
  match xs with
  | "A" :: _ => "ok\tPROVED\t1"
  | _ => "other"`, "a.go": `package probe
const Symbol = "readTag"
const VerdictGoAccepted = "GO_ACCEPTED"
func encode()string{return "` + tag + `"}`})
		r, e := goleanvet.Run(t.Context(), goleanvet.Options{LeanRoot: d, GoDirs: []string{d}})
		if e != nil {
			t.Fatal(e)
		}
		if !findDiag(r, "wire-parity", "PROVED") || findDiag(r, "wire-parity", "fake") || findDiag(r, "wire-parity", "tag") != (tag == "B") {
			t.Errorf("%s: %+v", tag, r.Diagnostics)
		}
	}
}

func TestContractScope(t *testing.T) {
	dir := t.TempDir()
	writeTree(t, dir, map[string]string{
		"a.go": `package p
const sym = "@[export real]"
func scan(){const maxSteps=64;if true{steps:=0;for steps<maxSteps{steps++};println(steps)}}`,
		"A.lean": `/- @[export fake] -/
@[export real] def f := 1
| [x, "missing"] => true`,
		"B.lean": "@[export second] def g := 1",
	})
	a, b := filepath.Join(dir, "A.lean"), filepath.Join(dir, "B.lean")
	r, err := goleanvet.Run(t.Context(), goleanvet.Options{LeanRoot: dir, GoDirs: []string{dir}, BridgeFiles: []string{a}, Manifest: &goleanvet.Manifest{Bridges: []goleanvet.BridgeContract{
		{LeanFile: a, Exports: []string{"real", "second"}, WireTags: []string{"Q"}, WireSubkinds: []string{"other"}, Verdicts: []string{"UNKNOWN"}},
		{LeanFile: b},
	}}})
	if err != nil {
		t.Fatal(err)
	}
	if r.Coverage.Complete || !findDiag(r, "dead-unknown", "steps < 64") || findDiag(r, "wire-parity", "fake") || findDiag(r, "wire-parity", "real") {
		t.Fatal(r)
	}
	for _, key := range []string{"second", "Q", "other", "UNKNOWN", "missing"} {
		if !findDiag(r, "wire-parity", key) {
			t.Errorf("missing %s: %+v", key, r.Diagnostics)
		}
	}
}
