package editor

import (
	"bufio"
	"context"
	"errors"
	"os"
	"strings"
	"testing"
	"time"
)

func TestFrames(t *testing.T) {
	for _, s := range []string{"", "Content-Length: 0\r\n\r\n", "Content-Length: 3\r\n\r\n{}", "Content-Length: 20000000\r\n\r\n", "Content-Length: 2\r\nContent-Length: 2\r\n\r\n{}"} {
		if _, err := readFrame(bufio.NewReader(strings.NewReader(s))); err == nil {
			t.Fatalf("accepted %q", s)
		}
	}
}

func TestEdits(t *testing.T) {
	file := os.Getenv("GOLEAN_EDIT_FILE")
	if file == "" {
		t.Skip("set GOLEAN_EDIT_FILE to a trusted Lean buffer path")
	}
	ctx, cancel := context.WithTimeout(t.Context(), 3*time.Minute)
	defer cancel()
	s, err := Open(ctx, file)
	if err != nil {
		t.Fatal(err)
	}
	defer s.Close()
	for i, body := range []string{"1", "0", "1"} {
		r, err := s.Check(ctx, i+1, "example : 1 = "+body+" := by\n  rfl\n", &Position{1, 2})
		if err != nil {
			t.Fatal(err)
		}
		t.Logf("%+v %s", r.Diagnostics, r.Goals)
		if (len(r.Diagnostics) > 0) != (i == 1) || r.Version != i+1 {
			t.Fatal("stale diagnostics")
		}
	}
	if _, err := s.Check(ctx, 2, "", nil); err == nil {
		t.Fatal("accepted stale revision")
	}
}

func TestImportedChange(t *testing.T) {
	dir := t.TempDir()
	path := dir + "/Helper.lean"
	if err := os.WriteFile(path, []byte("def answer := 1"), 0600); err != nil {
		t.Fatal(err)
	}
	before, err := inputs(dir)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(path, []byte("def answer := 2"), 0600); err != nil {
		t.Fatal(err)
	}
	after, err := inputs(dir)
	if err != nil || before == after {
		t.Fatal("stale helper snapshot", err)
	}
}

func TestVersionAndClosedErrors(t *testing.T) {
	s := &Session{version: 2}
	if _, err := s.Check(t.Context(), 2, "", nil); !errors.Is(err, ErrStaleVersion) || s.closed || s.version != 2 {
		t.Fatalf("repeated version: %v", err)
	}
	s.closed = true
	if _, err := s.Check(t.Context(), 2, "", nil); !errors.Is(err, ErrSessionClosed) {
		t.Fatalf("closed session: %v", err)
	}
}

func TestCloseIdempotent(t *testing.T) {
	s := &Session{}
	if err := s.Close(); err != nil {
		t.Fatalf("first Close: %v", err)
	}
	if err := s.Close(); err != nil {
		t.Fatalf("second Close: %v", err)
	}
	if _, err := s.Check(t.Context(), 1, "", nil); !errors.Is(err, ErrSessionClosed) {
		t.Fatalf("Check after Close = %v, want ErrSessionClosed", err)
	}
}
