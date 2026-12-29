package leanperf

import (
	"fmt"
	"maps"
	"slices"
	"sort"
	"strings"
)

// mutators maps the runtime's in-place updates to the parameter they
// update. Each copies the whole value when it is shared.
var mutators = map[string]int{
	"Array.push": 1, "Array.pop": 1, "Array.set": 1, "Array.set!": 1,
	"Array.setIfInBounds": 1, "Array.uset": 1, "Array.swap": 1, "Array.swapIfInBounds": 1,
	"ByteArray.push": 0, "ByteArray.set": 0, "ByteArray.set!": 0, "ByteArray.uset": 0,
	"ByteArray.copySlice": 2,
	"FloatArray.push":     0, "FloatArray.set": 0, "FloatArray.set!": 0, "FloatArray.uset": 0,
}

func mutator(name string) (int, bool) {
	if i, ok := mutators[name]; ok {
		return i, true
	}
	if strings.HasPrefix(name, "ByteArray.usetUInt") || strings.HasPrefix(name, "ByteArray.setUInt") {
		return 0, true
	}
	return 0, false
}

// A Finding is code that is likely to be slow for a reason its source
// does not show. Findings are hints: whether an update copies depends on
// reference counts that exist only when the program runs.
type Finding struct {
	Line   int    `json:"line"`   // line of the declaration in its module
	Check  string `json:"check"`  // copy, borrow, box or closure
	Func   string `json:"func"`   // source declaration
	Loop   bool   `json:"loop"`   // the function can run repeatedly
	Task   bool   `json:"task"`   // the function appears to run in a task
	Detail string `json:"detail"` // what happens and, if known, a remedy
}

// Likely reports whether f is worth reading first: an update that copies
// in a loop, or a reference count that tasks update in a loop. In Lake and
// Lean's data libraries the other findings were accurate but minor.
func (f Finding) Likely() bool {
	return f.Loop && (f.Check == "copy" || f.Check == "borrow" && f.Task)
}

type checker struct {
	*program
	updates  map[string][]bool // parameters whose value is updated in place
	readOnly map[string][]bool // owned parameters that are only read
	closures map[string][]bool // parameters the project passes a closure to
	loop     map[string]bool   // functions that can run repeatedly
	task     map[string]bool   // functions reachable from a task closure
	found    map[Finding]bool
	capped   map[string]bool // functions with too many paths to walk
}

func check(p *program) ([]Finding, []string) {
	c := &checker{program: p, updates: map[string][]bool{}, readOnly: map[string][]bool{}, closures: map[string][]bool{},
		found: map[Finding]bool{}, capped: map[string]bool{}}
	c.findLoops()
	c.findTasks()
	c.summarize()
	c.findClosures()
	// In a program, skip what main does not reach, such as the
	// originals of specialized functions.
	live := map[string]bool{}
	if d := p.decls["main"]; d != nil && d.Own {
		live["main"] = true
	} else {
		for n := range p.decls {
			live[n] = true
		}
	}
	c.reach(live)
	for _, d := range p.decls {
		if live[d.Name] && d.Own && d.Body != nil && !strings.HasSuffix(d.Name, "._boxed") {
			c.checkCopies(d)
			c.checkReadOnly(d)
			c.checkLoopCosts(d)
		}
	}
	fs := make([]Finding, 0, len(c.found))
	for f := range c.found {
		fs = append(fs, f)
	}
	sort.Slice(fs, func(i, j int) bool {
		a, b := fs[i], fs[j]
		if a.Line != b.Line {
			return a.Line < b.Line
		}
		return a.Check+a.Func+a.Detail < b.Check+b.Func+b.Detail
	})
	capped := []string{}
	for n := range c.capped {
		capped = append(capped, n)
	}
	sort.Strings(capped)
	return fs, capped
}

func (c *checker) report(d *decl, check, format string, args ...any) {
	name, line := c.source(d.Name)
	c.found[Finding{line, check, name, c.loop[d.Name], c.task[d.Name], fmt.Sprintf(format, args...)}] = true
}

// reach adds to set everything reachable from its members.
func (c *checker) reach(set map[string]bool) map[string]bool {
	var todo []string
	for n := range set {
		todo = append(todo, n)
	}
	for len(todo) > 0 {
		n := todo[len(todo)-1]
		todo = todo[:len(todo)-1]
		if d := c.decls[n]; d != nil {
			for m := range d.calls {
				if !set[m] {
					set[m] = true
					todo = append(todo, m)
				}
			}
		}
	}
	return set
}

// findLoops marks functions on a call cycle and everything they call.
func (c *checker) findLoops() {
	cyclic := map[string]bool{}
	index, low := map[string]int{}, map[string]int{}
	on := map[string]bool{}
	var stack []string
	var visit func(n string)
	visit = func(n string) {
		index[n] = len(index) + 1
		low[n] = index[n]
		stack = append(stack, n)
		on[n] = true
		d := c.decls[n]
		for m := range d.calls {
			if c.decls[m] == nil {
				continue
			}
			if index[m] == 0 {
				visit(m)
				low[n] = min(low[n], low[m])
			} else if on[m] {
				low[n] = min(low[n], index[m])
			}
		}
		if low[n] != index[n] {
			return
		}
		var scc []string
		for {
			m := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			on[m] = false
			scc = append(scc, m)
			if m == n {
				break
			}
		}
		if len(scc) > 1 || d.calls[n] {
			for _, m := range scc {
				cyclic[m] = true
			}
		}
	}
	for n := range c.decls {
		if index[n] == 0 {
			visit(n)
		}
	}
	c.loop = c.reach(cyclic)
}

// findTasks marks what runs in closures made by functions that start tasks.
func (c *checker) findTasks() {
	c.task = map[string]bool{}
	for _, d := range c.decls {
		if !d.Own {
			continue
		}
		starts := false
		for n := range d.calls {
			starts = starts || strings.HasPrefix(n, "Task.") || strings.HasSuffix(n, ".asTask") || strings.HasSuffix(n, "mapTask")
		}
		if starts {
			each(d.Body, func(s *stmt) {
				if s.E == "pap" {
					c.task[strings.TrimSuffix(s.Fn, "._boxed")] = true
				}
			})
		}
	}
	c.reach(c.task)
}

// findClosures marks the parameters that receive a closure made in the
// inspected modules, directly or through other functions.
func (c *checker) findClosures() {
	for n, d := range c.decls {
		c.closures[n] = make([]bool, len(d.Params))
	}
	for changed := true; changed; {
		changed = false
		for n, d := range c.decls {
			made := map[int]bool{}
			for i, p := range d.Params {
				made[p.X] = c.closures[n][i]
			}
			each(d.Body, func(s *stmt) {
				if s.E == "pap" && d.Own {
					made[s.X] = true
				}
			})
			each(d.Body, func(s *stmt) {
				if s.E != "call" {
					return
				}
				to := c.closures[s.Fn]
				for i, a := range s.Args {
					if i < len(to) && made[a] && !to[i] {
						to[i], changed = true, true
					}
				}
			})
		}
	}
}

// owns reports whether callee takes ownership of argument i.
func (c *checker) owns(callee string, i int) bool {
	d := c.decls[callee]
	return d == nil || i >= len(d.Params) || !d.Params[i].Borrow
}

func (c *checker) updated(callee string, i int) bool {
	if j, ok := mutator(callee); ok {
		return i == j
	}
	u := c.updates[callee]
	return i < len(u) && u[i]
}

// summarize computes updates, a least fixed point, and readOnly, a
// greatest one, over all functions.
func (c *checker) summarize() {
	for n, d := range c.decls {
		c.updates[n] = make([]bool, len(d.Params))
		ro := make([]bool, len(d.Params))
		for i, p := range d.Params {
			ro[i] = d.Body != nil && p.object() && !p.Borrow
		}
		c.readOnly[n] = ro
	}
	for changed := true; changed; {
		changed = false
		for n, d := range c.decls {
			if d.Body == nil {
				continue
			}
			from := origins(d)
			each(d.Body, func(s *stmt) {
				if s.E != "call" {
					return
				}
				for i, a := range s.Args {
					if c.updated(s.Fn, i) {
						for p := range from[a] {
							if !c.updates[n][p] {
								c.updates[n][p], changed = true, true
							}
						}
					}
				}
			})
			for i, p := range d.Params {
				if c.readOnly[n][i] && c.consumes(d.Body, p.X) {
					c.readOnly[n][i], changed = false, true
				}
			}
		}
	}
}

// origins maps each variable to the parameters whose storage it may be,
// following projections and join points.
func origins(d *decl) map[int]map[int]bool {
	from := map[int]map[int]bool{}
	for i, p := range d.Params {
		if p.object() {
			from[p.X] = map[int]bool{i: true}
		}
	}
	jps := map[int][]param{}
	each(d.Body, func(s *stmt) {
		if s.Op == "jp" {
			jps[s.X] = s.Params
		}
	})
	for changed := true; changed; {
		changed = false
		add := func(x, y int) {
			for p := range from[y] {
				if !from[x][p] {
					if from[x] == nil {
						from[x] = map[int]bool{}
					}
					from[x][p], changed = true, true
				}
			}
		}
		each(d.Body, func(s *stmt) {
			switch {
			case s.E == "proj":
				add(s.X, s.Args[0])
			case s.Op == "jmp":
				for i, a := range s.Args {
					if ps := jps[s.X]; i < len(ps) {
						add(ps[i].X, a)
					}
				}
			}
		})
	}
	return from
}

// consumes reports whether body keeps, returns or updates x, or passes it
// on to something that does. Reading fields and dropping x do not count.
func (c *checker) consumes(body []stmt, x int) bool {
	found := false
	each(body, func(s *stmt) {
		if s.E == "proj" || s.E == "sproj" || s.E == "isShared" {
			if s.E == "isShared" && s.Args[0] == x {
				found = true // the compiler will reuse its memory
			}
			return
		}
		if s.Op == "touch" && s.X == x || s.Op == "set" && s.X == x {
			found = true
		}
		for i, a := range s.Args {
			if a != x {
				continue
			}
			if s.E == "call" {
				if !c.owns(s.Fn, i) {
					continue
				}
				if ro := c.readOnly[s.Fn]; i < len(ro) && ro[i] {
					continue
				}
			}
			found = true
		}
	})
	return found
}

// checkReadOnly reports parameters that could be borrowed and that a loop
// passes unchanged on each iteration, so that every call touches the count.
func (c *checker) checkReadOnly(d *decl) {
	if d.Body == nil || !d.calls[d.Name] {
		return
	}
	param := map[int]bool{}
	for _, p := range d.Params {
		param[p.X] = true
	}
	each(d.Body, func(s *stmt) {
		if s.E != "call" {
			return
		}
		callee := c.decls[s.Fn]
		if callee == nil || !callee.Own {
			return
		}
		for i, a := range s.Args {
			if i < len(c.readOnly[s.Fn]) && c.readOnly[s.Fn][i] && param[a] && increments(d.Body, a) {
				c.report(callee, "borrow", "only reads %s but takes ownership of it, so each call from %s updates its reference count; try (%[1]s : @& T)",
					callee.paramName(i), first(c.source(d.Name)))
			}
		}
	})
}

func first(s string, _ int) string { return s }

func increments(body []stmt, x int) bool {
	found := false
	each(body, func(s *stmt) { found = found || s.Op == "inc" && s.X == x })
	return found
}

// checkLoopCosts reports heap-allocated numbers and unspecialized calls
// in functions that run repeatedly.
func (c *checker) checkLoopCosts(d *decl) {
	if !c.loop[d.Name] {
		return
	}
	each(d.Body, func(s *stmt) {
		if s.E == "box" && (s.Fn == "u64" || s.Fn == "usize" || s.Fn == "float") {
			c.report(d, "box", "allocates a heap object for each %s it stores", map[string]string{"u64": "UInt64", "usize": "USize", "float": "Float"}[s.Fn])
		}
		if s.E == "ap" {
			for i, p := range d.Params {
				if s.Args[0] == p.X && d.calls[d.Name] && c.closures[d.Name][i] {
					c.report(d, "closure", "calls %s through a closure on each iteration; try @[specialize]", d.paramName(i))
				}
			}
		}
	})
}

// A state is what is known on one path through a function.
type state struct {
	extra  map[int]bool // the path added a reference to this variable
	parent map[int]int  // projections: the record a variable came from
	field  map[int]int
	same   map[int]int // join point parameters: the argument passed
	konst  map[int]bool
	freed  map[[2]int]bool // record and field: the record gave up its reference
}

func (st *state) clone() *state {
	return &state{maps.Clone(st.extra), maps.Clone(st.parent), maps.Clone(st.field), maps.Clone(st.same), maps.Clone(st.konst), maps.Clone(st.freed)}
}

func (st *state) id(x int) int {
	for {
		y, ok := st.same[x]
		if !ok {
			return x
		}
		x = y
	}
}

// key encodes the part of st that can matter to code that uses only the
// variables in live, so that paths that differ elsewhere can be merged.
func (st *state) key(live map[int]bool) string {
	var b strings.Builder
	seen := map[int]bool{}
	for _, x := range slices.Sorted(maps.Keys(live)) {
		y := st.id(x)
		fmt.Fprintf(&b, "%d=%d;", x, y)
		for !seen[y] {
			seen[y] = true
			p, ok := st.parent[y]
			if !ok {
				fmt.Fprintf(&b, "%d:%t,%t;", y, st.extra[y], st.konst[y])
				break
			}
			p = st.id(p)
			f := st.field[y]
			fmt.Fprintf(&b, "%d:%t,%t,%d.%d,%t;", y, st.extra[y], st.konst[y], p, f, st.freed[[2]int{p, f}])
			y = p
		}
	}
	return b.String()
}

const maxPaths = 20000

// checkCopies walks the paths of d and reports in-place updates of values
// that something else on the path still refers to.
func (c *checker) checkCopies(d *decl) {
	borrowed := map[int]int{}
	for i, p := range d.Params {
		if p.Borrow {
			borrowed[p.X] = i
		}
	}
	params := map[int]int{}
	for i, p := range d.Params {
		params[p.X] = i
	}
	jps := map[int]*stmt{}
	each(d.Body, func(s *stmt) {
		if s.Op == "jp" {
			jps[s.X] = s
		}
	})
	later, entry := c.mentions(d.Body, jps)
	visited := map[string]bool{} // join points, by the state on entry
	paths := 0
	type spot struct {
		s   *stmt
		why string
	}
	seen := map[spot]bool{}

	// holder says what else refers to x once this path passes it on.
	holder := func(st *state, x int, live map[int]bool) string {
		x = st.id(x)
		if !st.extra[x] || st.konst[x] {
			return ""
		}
		name := func(x int) string {
			path := ""
			for {
				if i, ok := params[x]; ok {
					return path + d.paramName(i)
				}
				p, ok := st.parent[x]
				if !ok {
					return path + "a local value"
				}
				path += fmt.Sprintf("field %d of ", st.field[x]+1)
				x = p
			}
		}
		if i, ok := borrowed[x]; ok {
			return d.paramName(i) + ", which the caller still holds"
		}
		if live[x] {
			return name(x) + ", which is used again later"
		}
		// A record holds its fields for as long as it exists, which is
		// while it is used, or while a record holding it exists.
		path := ""
		for {
			p, ok := st.parent[x]
			if !ok {
				return ""
			}
			p = st.id(p)
			if st.freed[[2]int{p, st.field[x]}] {
				return ""
			}
			path += fmt.Sprintf("field %d of ", st.field[x]+1)
			if i, ok := borrowed[p]; ok {
				return path + d.paramName(i) + ", which the caller still holds"
			}
			if live[p] {
				return path + name(p) + ", which still refers to it"
			}
			x = p
		}
	}

	var walk func(body []stmt, st *state)
	walk = func(body []stmt, st *state) {
		if paths > maxPaths {
			c.capped[d.Name] = true
			return
		}
		for i := range body {
			s := &body[i]
			switch s.Op {
			case "inc":
				st.extra[st.id(s.X)] = true
			case "dec":
				// Dropping a field the path never counted drops the
				// record's own reference, before its memory is reused.
				x := st.id(s.X)
				if p, ok := st.parent[x]; ok && !st.extra[x] {
					st.freed[[2]int{st.id(p), st.field[x]}] = true
				}
				delete(st.extra, x)
			case "let":
				switch s.E {
				case "proj":
					st.parent[s.X] = st.id(s.Args[0])
					st.field[s.X] = s.I
				case "call":
					if len(s.Args) == 0 {
						st.konst[s.X] = true
					}
					for j, a := range s.Args {
						if a < 0 || !c.updated(s.Fn, j) || !c.owns(s.Fn, j) {
							continue
						}
						live := map[int]bool{}
						for x := range later[&body[i]] {
							live[st.id(x)] = true
						}
						if h := holder(st, a, live); h != "" && !seen[spot{s, h}] {
							seen[spot{s, h}] = true
							c.report(d, "copy", "%s updates %s: this copies it", short(s.Fn), h)
						}
					}
				}
			case "case":
				for _, a := range s.Alts {
					paths++
					walk(a, st.clone())
				}
			case "jmp":
				j := jps[s.X]
				next := st.clone()
				for k, a := range s.Args {
					if k < len(j.Params) && a >= 0 {
						next.same[j.Params[k].X] = st.id(a)
					}
				}
				live := maps.Clone(entry[s.X])
				for _, p := range j.Params {
					live[p.X] = true
				}
				if k := fmt.Sprint(s.X, " ", next.key(live)); !visited[k] {
					visited[k] = true
					paths++
					walk(j.Body, next)
				}
			}
		}
	}
	walk(d.Body, &state{map[int]bool{}, map[int]int{}, map[int]int{}, map[int]int{}, map[int]bool{}, map[[2]int]bool{}})
}

func short(name string) string {
	if i := strings.Index(name, "._at_."); i >= 0 {
		name = name[:i]
	}
	return strings.TrimSuffix(name, "._redArg")
}

// mentions returns the variables that may be used after each statement,
// following jumps, and those used from each join point.
func (c *checker) mentions(body []stmt, jps map[int]*stmt) (after map[*stmt]map[int]bool, entry map[int]map[int]bool) {
	after = map[*stmt]map[int]bool{}
	entry = map[int]map[int]bool{}
	var walk func(body []stmt) map[int]bool
	walk = func(body []stmt) map[int]bool {
		live := map[int]bool{}
		for i := len(body) - 1; i >= 0; i-- {
			s := &body[i]
			after[s] = maps.Clone(live)
			switch s.Op {
			case "let":
				delete(live, s.X)
			case "jp":
				continue // handled when jumped to
			case "case":
				for _, a := range s.Alts {
					maps.Copy(live, walk(a))
				}
				live[s.X] = true
			case "jmp":
				maps.Copy(live, entry[s.X])
			default:
				if s.Op != "ret" {
					live[s.X] = true
				}
			}
			for _, a := range s.Args {
				if a >= 0 {
					live[a] = true
				}
			}
		}
		return live
	}
	// A join point's body can only jump to join points declared before it
	// or inside it, so visit declarations in order.
	var decl func(body []stmt)
	decl = func(body []stmt) {
		for i := range body {
			s := &body[i]
			if s.Op == "jp" {
				decl(s.Body)
				live := walk(s.Body)
				for _, p := range s.Params {
					delete(live, p.X)
				}
				entry[s.X] = live
			}
			for _, a := range s.Alts {
				decl(a)
			}
		}
	}
	decl(body)
	walk(body)
	return after, entry
}
