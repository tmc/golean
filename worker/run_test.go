package worker

import (
	"context"
	"errors"
	"fmt"
	"os/exec"
	"testing"
	"time"
)

func TestRun(t *testing.T) {
	for _, tt := range []struct {
		name, script string
		want         error
	}{
		{"limit", "printf 12345", ErrLimit}, {"stderr", "yes x >&2", ErrLimit},
		{"deadline", "sleep 5", context.DeadlineExceeded},
		{"crash", "printf 0; exit 3", nil},
	} {
		t.Run(tt.name, func(t *testing.T) {
			timeout := 10 * time.Second
			if tt.want == context.DeadlineExceeded {
				timeout = 500 * time.Millisecond
			}
			ctx, cancel := context.WithTimeout(t.Context(), timeout)
			defer cancel()
			data, err := Run(ctx, exec.Command("sh", "-c", tt.script), nil, 4)
			if data != nil || err == nil || tt.want != nil && !errors.Is(err, tt.want) {
				t.Fatalf("Run = %q, %v", data, err)
			}
			next, stop := context.WithTimeout(t.Context(), 3*time.Second)
			defer stop()
			data, err = Run(next, exec.Command("cat"), []byte("0"), 1)
			if string(data) != "0" || err != nil {
				t.Fatalf("restart: %q, %v", data, err)
			}
		})
	}
}

func ExampleRun() {
	ctx, cancel := context.WithTimeout(context.Background(), time.Second)
	defer cancel()
	b, err := Run(ctx, exec.Command("cat"), []byte("0"), 1024)
	fmt.Println(string(b), err)
	// Output: 0 <nil>
}

func ExampleRunQuiet() {
	ctx, cancel := context.WithTimeout(context.Background(), time.Second)
	defer cancel()
	out, err := RunQuiet(ctx, exec.Command("sh", "-c", "echo panic >&2; echo 0"), nil, 64)
	fmt.Println(out == nil, err != nil)
	// Output: true true
}

func TestRunCaptured(t *testing.T) {
	for _, tt := range []struct {
		name, script string
		quiet        bool
		code         int
	}{
		{"exit", "printf out; printf err >&2; exit 7", false, 7},
		{"quiet", "printf out; printf err >&2", true, 0},
		{"stdout limit", "printf 1234", false, -1},
		{"stderr limit", "printf 1234 >&2", false, -1},
	} {
		t.Run(tt.name, func(t *testing.T) {
			ctx, cancel := context.WithTimeout(t.Context(), 3*time.Second)
			defer cancel()
			r, err := RunCaptured(ctx, exec.Command("sh", "-c", tt.script), nil, 3, 3, tt.quiet)
			if tt.code < 0 {
				if !errors.Is(err, ErrLimit) {
					t.Fatalf("limit: %v", err)
				}
				return
			}
			if err == nil || r.ExitCode != tt.code || string(r.Stdout) != "out" || string(r.Stderr) != "err" {
				t.Fatalf("got %+v, %v", r, err)
			}
		})
	}
}

func ExampleRunCaptured() {
	ctx, cancel := context.WithTimeout(context.Background(), time.Second)
	defer cancel()
	r, err := RunCaptured(ctx, exec.Command("cat"), []byte("ok"), 16, 16, false)
	fmt.Println(string(r.Stdout), r.ExitCode, err)
	// Output: ok 0 <nil>
}
