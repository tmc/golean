package environment

import (
	"bufio"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

func TestSessionMissingNonce(t *testing.T) {
	// Leave the stream open after the worker rejects a malformed request.
	// The client must recognize the error without waiting for EOF.
	r, w := io.Pipe()
	defer r.Close()
	s := &Session{
		in: struct {
			io.Writer
			io.Closer
		}{io.Discard, w},
		out: bufio.NewReader(io.MultiReader(strings.NewReader("error  \"bad request\"\n"), r)),
	}
	defer s.Close()
	ctx, cancel := context.WithTimeout(t.Context(), 2*time.Second)
	defer cancel()
	err := s.Ping(ctx)
	if err == nil || ctx.Err() != nil {
		t.Fatalf("Ping = %v, want worker error before timeout", err)
	}
}

// Each operation inspects one declaration except Batch, which reads eight
// in a single process. Rebuild includes the edit, Lake build and inspection.
func BenchmarkInspect(b *testing.B) {
	release := os.Getenv("GOLEAN_TEST_RELEASE")
	if release == "" {
		b.Skip("set GOLEAN_TEST_RELEASE to a reviewed release")
	}
	dir := b.TempDir()
	var src strings.Builder
	var names []string
	for i := range 8 {
		name := fmt.Sprintf("item%d", i)
		fmt.Fprintf(&src, "theorem %s : %d = %d := rfl\n", name, i, i)
		names = append(names, name)
	}
	p := lake.Project{
		Name:      "bench",
		Release:   release,
		Libraries: []string{"Bench"},
		Files:     map[string]string{"Bench.lean": src.String()},
	}
	if _, err := p.Materialize(dir); err != nil {
		b.Fatal(err)
	}
	tc, err := toolchain.Subprocess(b.Context(), dir)
	if err != nil {
		b.Fatal(err)
	}
	build := func(b *testing.B) {
		b.Helper()
		if _, err := lake.Build(b.Context(), tc, dir, lake.BuildOptions{}, "Bench"); err != nil {
			b.Fatal(err)
		}
	}
	build(b)
	for _, test := range []struct {
		name  string
		decls []string
	}{
		{"Cold", names[:1]},
		{"Batch", names},
	} {
		b.Run(test.name, func(b *testing.B) {
			for b.Loop() {
				if _, err := Inspect(b.Context(), dir, "Bench", test.decls...); err != nil {
					b.Fatal(err)
				}
			}
		})
	}
	warm := func(b *testing.B) *Session {
		b.Helper()
		s, err := OpenSession(b.Context(), tc, dir)
		if err != nil {
			b.Fatal(err)
		}
		b.Cleanup(func() { s.Close() })
		if _, err := s.Inspect(b.Context(), "Bench", names[0]); err != nil {
			b.Fatal(err)
		}
		return s
	}
	b.Run("Warm", func(b *testing.B) {
		s := warm(b)
		for b.Loop() {
			if _, err := s.Inspect(b.Context(), "Bench", names[0]); err != nil {
				b.Fatal(err)
			}
		}
	})
	b.Run("Rebuild", func(b *testing.B) {
		s := warm(b)
		i := 0
		for b.Loop() {
			i++
			name := fmt.Sprintf("added%d", i)
			text := src.String() + "theorem " + name + " : True := trivial\n"
			if err := os.WriteFile(filepath.Join(dir, "Bench.lean"), []byte(text), 0600); err != nil {
				b.Fatal(err)
			}
			build(b)
			if _, err := s.Inspect(b.Context(), "Bench", name); err != nil {
				b.Fatal(err)
			}
		}
	})
}

// Feed a rejected request followed by a valid reply and a protocol error.
func TestSessionRecovery(t *testing.T) {
	in, requests := io.Pipe()
	replies, out := io.Pipe()
	defer replies.Close()
	defer in.Close()
	s := &Session{in: requests, out: bufio.NewReader(replies)}
	defer s.Close()
	go func() {
		defer out.Close()
		dec := json.NewDecoder(in)
		for _, line := range []string{`error %s "missing"`, `query %s {"ok":true}`, `query %s {`} {
			var req serveRequest
			if err := dec.Decode(&req); err != nil {
				return
			}
			if _, err := fmt.Fprintf(out, line+"\n", req.Nonce); err != nil {
				return
			}
		}
	}()
	ctx, cancel := context.WithTimeout(t.Context(), 2*time.Second)
	defer cancel()
	if err := s.Ping(ctx); !errors.Is(err, ErrQuery) {
		t.Fatalf("rejection: %v", err)
	}
	if err := s.Ping(ctx); err != nil {
		t.Fatal(err)
	}
	if err := s.Ping(ctx); err == nil || errors.Is(err, ErrQuery) {
		t.Fatalf("bad JSON: %v", err)
	}
	if err := s.Ping(ctx); !errors.Is(err, ErrSessionClosed) {
		t.Fatalf("after protocol error: %v", err)
	}
}
