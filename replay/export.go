package replay

import (
	"encoding/json"
	"fmt"
	"io"
	"regexp"
	"strings"
)

// CheckExport checks that a Lean NDJSON export contains a theorem
// declaration for every requested name. At least one name is required.
// Separate string components with dots and quote a component containing
// dots with « and ». For example, A.«b.c» differs from A.b.c.
//
// CheckExport reads through the end of the stream even after finding all
// targets. It checks coverage only. A kernel checker must still validate
// the export and the proofs.
func CheckExport(r io.Reader, theorems []string) error {
	if len(theorems) == 0 {
		return fmt.Errorf("no theorems requested")
	}

	// Lean interns names by prefix and component. A reference to a name
	// (for example in an expression) is not a theorem declaration.
	type component struct {
		Pre int
		Str string
	}
	names := make(map[component]int)
	known := map[int]bool{0: true} // anonymous root
	declared := make(map[int]bool)
	dec := json.NewDecoder(r)
	for {
		var rec struct {
			In  int
			Str *component
			Num *struct{ Pre int }
			Thm *struct{ Name int }
		}
		if err := dec.Decode(&rec); err == io.EOF {
			break
		} else if err != nil {
			return fmt.Errorf("decode export: %w", err)
		}
		if rec.Str != nil || rec.Num != nil {
			if rec.In <= 0 || known[rec.In] || rec.Thm != nil || rec.Str != nil && rec.Num != nil {
				return fmt.Errorf("invalid export name index %d", rec.In)
			}
			// Numeric components occupy indices too, but cannot
			// match a string component with the same spelling.
			if rec.Str != nil {
				if !known[rec.Str.Pre] || names[*rec.Str] != 0 {
					return fmt.Errorf("invalid export name at index %d", rec.In)
				}
				names[*rec.Str] = rec.In
			} else if !known[rec.Num.Pre] {
				return fmt.Errorf("unknown export prefix %d", rec.Num.Pre)
			}
			known[rec.In] = true
		}
		if rec.Thm != nil {
			id := rec.Thm.Name
			if id == 0 || !known[id] || declared[id] {
				return fmt.Errorf("invalid export theorem index %d", id)
			}
			declared[id] = true
		}
	}
	for _, target := range theorems {
		if !exportName.MatchString(target) {
			return fmt.Errorf("invalid theorem name %q", target)
		}
		id := 0
		for _, part := range exportComponent.FindAllString(target, -1) {
			part = strings.TrimSuffix(strings.TrimPrefix(part, "«"), "»")
			id = names[component{id, part}]
			if id == 0 {
				break
			}
		}
		if !declared[id] {
			return fmt.Errorf("export missing theorem %s", target)
		}
	}
	return nil
}

const exportPart = `«[^»]+»|[^.«»\s]+`

var (
	exportComponent = regexp.MustCompile(exportPart)
	exportName      = regexp.MustCompile(`^(` + exportPart + `)(\.(` + exportPart + `))*$`)
)
