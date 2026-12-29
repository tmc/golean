package leanperf

import (
	"bufio"
	"encoding/json"
	"fmt"
	"io"
	"strings"
)

// A param is a function or join point parameter.
type param struct {
	X      int    `json:"x"`
	Type   string `json:"ty"`
	Borrow bool   `json:"borrow"`
}

func (p param) object() bool { return p.Type == "obj" || p.Type == "tobj" }

// A stmt is one IR statement. Op is let, jp, set, touch, inc, dec, case,
// ret or jmp. X is the variable it defines or acts on.
type stmt struct {
	Op     string   `json:"op"`
	X      int      `json:"x"`
	Type   string   `json:"ty"`
	E      string   `json:"e"` // for let: ctor, call, pap, ap, proj, box, ...
	Fn     string   `json:"fn"`
	I      int      `json:"i"`
	Args   []int    `json:"args"` // -1 is an erased argument
	Params []param  `json:"params"`
	Body   []stmt   `json:"body"`
	Alts   [][]stmt `json:"alts"`
}

type decl struct {
	Name    string   `json:"name"`
	Names   []string `json:"names"` // source parameter names
	Params  []param  `json:"params"`
	Body    []stmt   `json:"body"`
	Line    int      `json:"line"`
	Own     bool     `json:"own"` // defined in an inspected module
	Missing bool     `json:"missing"`

	calls map[string]bool // functions it calls or closes over
}

// paramName returns the source name of parameter i when the compiler
// kept the parameter list.
func (d *decl) paramName(i int) string {
	if len(d.Names) >= len(d.Params) && d.Names[i] != "" && !strings.Contains(d.Names[i], "inst") {
		return d.Names[i]
	}
	return fmt.Sprintf("argument %d", i+1)
}

type program struct {
	decls map[string]*decl
	lines map[string]int
}

// read reads the output of dump.lean. A final record of declaration lines
// marks the end, so that a dump cut short is not taken for a clean one.
func read(r io.Reader) (*program, error) {
	p := &program{decls: map[string]*decl{}, lines: map[string]int{}}
	br := bufio.NewReader(r)
	done := false
	for {
		line, err := br.ReadBytes('\n')
		if len(line) > 1 {
			var d struct {
				decl
				Lines map[string]int `json:"lines"`
			}
			if err := json.Unmarshal(line, &d); err != nil {
				return nil, fmt.Errorf("read IR: %w", err)
			}
			switch {
			case done:
				return nil, fmt.Errorf("read IR: data after final record")
			case d.Lines != nil:
				p.lines = d.Lines
				done = true
			case d.Name == "":
				return nil, fmt.Errorf("read IR: declaration without a name")
			case p.decls[d.Name] != nil:
				return nil, fmt.Errorf("read IR: duplicate declaration %s", d.Name)
			default:
				p.decls[d.Name] = &d.decl
			}
		}
		if err == io.EOF {
			break
		}
		if err != nil {
			return nil, fmt.Errorf("read IR: %w", err)
		}
	}
	if !done {
		return nil, fmt.Errorf("read IR: missing final record")
	}
	for _, d := range p.decls {
		d.calls = map[string]bool{}
		each(d.Body, func(s *stmt) {
			if s.E == "call" || s.E == "pap" {
				d.calls[s.Fn] = true
			}
		})
	}
	return p, nil
}

// each calls f for every statement in body, including nested ones.
func each(body []stmt, f func(*stmt)) {
	for i := range body {
		s := &body[i]
		f(s)
		each(s.Body, f)
		for _, a := range s.Alts {
			each(a, f)
		}
	}
}

// source returns the declaration a compiler-generated name came from and
// its line. Specializations are charged to the function that needed them.
func (p *program) source(name string) (string, int) {
	if i := strings.LastIndex(name, "._at_."); i >= 0 {
		name = name[i+len("._at_."):]
	}
	for n := name; n != ""; {
		if l, ok := p.lines[n]; ok {
			return n, l
		}
		i := strings.LastIndex(n, ".")
		if i < 0 {
			break
		}
		n = n[:i]
	}
	return name, 0
}
