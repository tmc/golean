package rehearse

import (
	"encoding/json"
	"fmt"
	"io"
	"strings"
)

// FormatSummary returns a concise single-line summary of r with status counts.
func (r *Report) FormatSummary() string {
	if r == nil {
		return "rehearse: nil report"
	}
	return fmt.Sprintf("rehearse (%s -> %s): verdict=%s | passed=%d expected_change=%d failed=%d incomplete=%d skipped=%d missing_prerequisite=%d (total=%d)",
		r.From, r.To, r.Verdict,
		r.Summary.Passed, r.Summary.ExpectedChange, r.Summary.Failed,
		r.Summary.Incomplete, r.Summary.Skipped, r.Summary.MissingPrerequisite, r.Summary.Total)
}

// WriteJSON encodes r as deterministic indented JSON to w.
func WriteJSON(w io.Writer, r *Report) error {
	if r == nil {
		return fmt.Errorf("write json report: nil report")
	}
	enc := json.NewEncoder(w)
	enc.SetIndent("", "  ")
	if err := enc.Encode(r); err != nil {
		return fmt.Errorf("write json report: %w", err)
	}
	return nil
}

// WriteText writes a deterministic human-readable rehearsal report to w.
func WriteText(w io.Writer, r *Report) error {
	if r == nil {
		return fmt.Errorf("write text report: nil report")
	}
	var b strings.Builder
	fmt.Fprintf(&b, "golean rehearse report (schema=%s verdict=%s)\n", r.Schema, r.Verdict)
	fmt.Fprintf(&b, "transition: %s -> %s (checked-in liblean: %s)\n", r.From, r.To, r.CheckedInRelease)
	fmt.Fprintf(&b, "summary: passed=%d expected_change=%d failed=%d incomplete=%d skipped=%d missing_prerequisite=%d total=%d\n",
		r.Summary.Passed, r.Summary.ExpectedChange, r.Summary.Failed,
		r.Summary.Incomplete, r.Summary.Skipped, r.Summary.MissingPrerequisite, r.Summary.Total)

	for i, p := range r.Phases {
		fmt.Fprintf(&b, "\n[%d] %s (%s) [%s]\n", i+1, p.Name, p.ID, p.Status)
		if p.Summary != "" {
			fmt.Fprintf(&b, "    %s\n", p.Summary)
		}
		for _, c := range p.Checks {
			fmt.Fprintf(&b, "    - %-32s [%-20s] %s\n", c.Name, c.Status, c.Summary)
			for _, det := range c.Details {
				fmt.Fprintf(&b, "        %s\n", det)
			}
		}
		for _, note := range p.Notes {
			fmt.Fprintf(&b, "    note: %s\n", note)
		}
	}

	if len(r.Disclosures) > 0 {
		b.WriteString("\ndisclosures:\n")
		for _, d := range r.Disclosures {
			fmt.Fprintf(&b, "  - %s\n", d)
		}
	}
	if len(r.Skips) > 0 {
		b.WriteString("\nskips:\n")
		for _, s := range r.Skips {
			fmt.Fprintf(&b, "  - %s\n", s)
		}
	}
	if len(r.Limitations) > 0 {
		b.WriteString("\nlimitations:\n")
		for _, l := range r.Limitations {
			fmt.Fprintf(&b, "  - %s\n", l)
		}
	}

	if _, err := io.WriteString(w, b.String()); err != nil {
		return fmt.Errorf("write text report: %w", err)
	}
	return nil
}
