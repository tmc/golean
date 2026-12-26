//go:build unix

package editor

import (
	"bufio"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// TestCancelServer runs in a child of TestCancelRequest. The child leaves a
// descendant holding fd 3 open so that group cleanup is observable by EOF.
func TestCancelServer(t *testing.T) {
	if os.Getenv("GOLEAN_TEST_CANCEL_SERVER") != "1" {
		t.Skip("subprocess helper")
	}
	sleep := exec.Command("sleep", "30")
	sleep.Stdout = os.NewFile(3, "group")
	if err := sleep.Start(); err != nil {
		t.Fatal(err)
	}
	fmt.Fprint(os.Stderr, strings.Repeat("x", 70<<10))
	in := bufio.NewReader(os.Stdin)
	for {
		msg, err := readFrame(in)
		if err != nil {
			t.Fatal(err)
		}
		var m struct {
			Method string
			ID     int
			Params struct{ ID int }
		}
		if err := json.Unmarshal(msg, &m); err != nil {
			t.Fatal(err)
		}
		switch m.Method {
		case "initialize":
			reply := fmt.Sprintf(`{"id":%d,"result":{}}`, m.ID)
			fmt.Fprintf(os.Stdout, "Content-Length: %d\r\n\r\n%s", len(reply), reply)
		case "textDocument/waitForDiagnostics":
			fmt.Fprint(sleep.Stdout, "r")
		case "$/cancelRequest":
			fmt.Fprint(sleep.Stdout, m.Params.ID)
			// Ignore the request. The client must still stop the group.
		}
	}
}

func TestCancelRequest(t *testing.T) {
	r, w, err := os.Pipe()
	if err != nil {
		t.Fatal(err)
	}
	defer r.Close()
	defer w.Close()
	ctx, stop := context.WithTimeout(t.Context(), 15*time.Second)
	defer stop()
	deadline, _ := ctx.Deadline()
	if err := r.SetReadDeadline(deadline); err != nil {
		t.Fatal(err)
	}
	cmd := exec.CommandContext(ctx, os.Args[0], "-test.run=^TestCancelServer$")
	cmd.Env = append(os.Environ(), "GOLEAN_TEST_CANCEL_SERVER=1")
	cmd.ExtraFiles = []*os.File{w}
	cmd.Dir = t.TempDir()
	s, err := OpenCommand(filepath.Join(cmd.Dir, "Probe.lean"), cmd)
	if err != nil {
		t.Fatal(err)
	}
	defer s.Close()
	w.Close()
	check, cancel := context.WithCancel(ctx)
	defer cancel()
	result := make(chan error, 1)
	go func() {
		_, err := s.Check(check, 1, "def x := 1", nil)
		result <- err
	}()
	var ready [1]byte
	if _, err := io.ReadFull(r, ready[:]); err != nil || ready[0] != 'r' {
		t.Fatalf("waiting for request: %q, %v", ready, err)
	}
	cancel()
	if err := <-result; !errors.Is(err, context.Canceled) {
		t.Fatalf("Check: %v", err)
	}
	if b, err := io.ReadAll(r); err != nil || string(b) != "2" {
		t.Fatalf("waiting for cancellation of request 2 and process group exit: %q, %v", b, err)
	}
	if got := len(s.Stderr()); got != 64<<10 {
		t.Fatalf("stderr length = %d", got)
	}
	if _, err := s.Check(ctx, 2, "", nil); err == nil {
		t.Fatal("session still open after cancellation")
	}
}
