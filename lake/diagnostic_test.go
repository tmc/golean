package lake

import "testing"

func TestParseDiagnostics(t *testing.T) {
	sample := `info: [1/2] Building Spec
error: Spec.lean:12:4: error: type mismatch
  rfl
has type
  1 = 1
Spec.lean:20:0: warning: declaration uses 'sorry'
error: build failed
`
	diags := ParseDiagnostics(sample)
	if len(diags) != 4 {
		t.Fatalf("got %d diagnostics, want 4: %+v", len(diags), diags)
	}
	if diags[1].File != "Spec.lean" || diags[1].Line != 12 || diags[1].Column != 4 || diags[1].Severity != "error" {
		t.Fatalf("unexpected diagnostic[1]: %+v", diags[1])
	}
	if diags[2].File != "Spec.lean" || diags[2].Line != 20 || diags[2].Severity != "warning" {
		t.Fatalf("unexpected diagnostic[2]: %+v", diags[2])
	}
}
