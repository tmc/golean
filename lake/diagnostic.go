package lake

import (
	"regexp"
	"strconv"
	"strings"
)

// Diagnostic is a structured compiler or elaborator message parsed from
// Lean or Lake output.
type Diagnostic struct {
	File     string `json:"file,omitempty"`
	Line     int    `json:"line,omitempty"`
	Column   int    `json:"column,omitempty"`
	Severity string `json:"severity"`
	Message  string `json:"message"`
}

// String formats d in Lean's standard file:line:col: severity: message form.
func (d Diagnostic) String() string {
	var b strings.Builder
	if d.File != "" {
		b.WriteString(d.File)
		if d.Line > 0 {
			b.WriteByte(':')
			b.WriteString(strconv.Itoa(d.Line))
			b.WriteByte(':')
			b.WriteString(strconv.Itoa(d.Column))
		}
		b.WriteString(": ")
	}
	if d.Severity != "" {
		b.WriteString(d.Severity)
		b.WriteString(": ")
	}
	b.WriteString(d.Message)
	return b.String()
}

var (
	diagLocRe   = regexp.MustCompile(`^(?:(?:error|warning|info):\s+)?(.+?):(\d+):(\d+):\s*(error|warning|info):\s*(.*)$`)
	diagPlainRe = regexp.MustCompile(`^(error|warning|info):\s+(.+)$`)
)

// ParseDiagnostics extracts Lean and Lake diagnostics from combined or
// individual command output streams.
func ParseDiagnostics(output string) []Diagnostic {
	var out []Diagnostic
	lines := strings.Split(strings.ReplaceAll(output, "\r\n", "\n"), "\n")
	for _, raw := range lines {
		line := strings.TrimRight(raw, " \t")
		if strings.TrimSpace(line) == "" {
			continue
		}
		if m := diagLocRe.FindStringSubmatch(line); m != nil {
			ln, _ := strconv.Atoi(m[2])
			col, _ := strconv.Atoi(m[3])
			out = append(out, Diagnostic{
				File:     strings.TrimSpace(m[1]),
				Line:     ln,
				Column:   col,
				Severity: m[4],
				Message:  strings.TrimSpace(m[5]),
			})
			continue
		}
		if m := diagPlainRe.FindStringSubmatch(line); m != nil {
			// Skip Lake summary lines like "error: build failed" if we already
			// have more specific diagnostics, or keep them as plain diagnostics.
			out = append(out, Diagnostic{
				Severity: m[1],
				Message:  strings.TrimSpace(m[2]),
			})
			continue
		}
		// Indented continuation line belongs to the previous diagnostic.
		if len(out) > 0 && (strings.HasPrefix(raw, " ") || strings.HasPrefix(raw, "\t")) {
			out[len(out)-1].Message += "\n" + line
		}
	}
	return out
}
