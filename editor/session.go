package editor

import (
	"bufio"
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net/url"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/tmc/golean/toolchain"
)

// Position uses zero-based lines and UTF-16 character offsets.
type Position struct {
	Line      int `json:"line"`
	Character int `json:"character"`
}

// Diagnostic is a Lean language server message.
type Diagnostic struct {
	Range    struct{ Start, End Position } `json:"range"`
	Message  string                        `json:"message"`
	Severity int                           `json:"severity"`
}

// Report describes exactly one edit. Goals are present when requested.
type Report struct {
	Version     int             `json:"version"`
	Diagnostics []Diagnostic    `json:"diagnostics"`
	Goals       json.RawMessage `json:"goals,omitempty"`
}

// Session serializes edits to a single file. Start a new session after
// changing imports on disk or canceling an edit. Obtain one with Open.
type Session struct {
	mu          sync.Mutex
	cmd         *exec.Cmd
	in          io.WriteCloser
	out         *bufio.Reader
	uri         string
	id, version int
	report      Report
	closed      bool
	snapshot    [32]byte
}

type object = map[string]any

func uri(path string) string {
	return (&url.URL{Scheme: "file", Path: filepath.ToSlash(path)}).String()
}

// Open starts the project's pinned Lean language server. The context
// controls the lifetime of the session. Only open trusted projects.

func Open(ctx context.Context, file string) (*Session, error) {
	path, err := filepath.Abs(file)
	if err != nil {
		return nil, err
	}
	dir, err := toolchain.Find(filepath.Dir(path))
	if err != nil {
		return nil, err
	}
	snapshot, err := inputs(dir)
	if err != nil {
		return nil, err
	}
	tc, err := toolchain.Subprocess(ctx, dir)
	if err != nil {
		return nil, err
	}
	cmd := tc.Command(ctx, "lean", "--server")
	cmd.Dir = dir
	cmd.WaitDelay = time.Second
	in, err := cmd.StdinPipe()
	if err != nil {
		return nil, err
	}
	out, err := cmd.StdoutPipe()
	if err != nil {
		in.Close()
		return nil, err
	}
	if err := cmd.Start(); err != nil {
		return nil, err
	}
	s := &Session{snapshot: snapshot, cmd: cmd, in: in, out: bufio.NewReader(out), uri: uri(path)}
	if _, err := s.request("initialize", object{"processId": nil, "rootUri": uri(dir), "capabilities": object{}}); err != nil {
		s.Close()
		return nil, err
	}
	if err := s.notify("initialized", object{}); err != nil {
		s.Close()
		return nil, err
	}
	return s, nil
}

// Close stops the server. It is safe to call twice.

func (s *Session) Close() error {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return nil
	}
	s.closed = true
	s.in.Close()
	_ = s.cmd.Process.Kill()
	_ = s.cmd.Wait()
	return nil
}

// Check replaces the entire buffer. Versions must increase. A non-nil
// cursor also requests the current goals at that position.

func (s *Session) Check(ctx context.Context, version int, text string, cursor *Position) (Report, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed || version <= s.version {
		return Report{}, errors.New("closed session or stale version")
	}
	if err := ctx.Err(); err != nil {
		return Report{}, err
	}
	if err := s.fresh(); err != nil {
		return Report{}, err
	}
	stop := context.AfterFunc(ctx, func() { _ = s.cmd.Process.Kill() })
	r, err := s.check(version, text, cursor)
	if err == nil {
		err = s.fresh()
	}
	if !stop() || err != nil {
		s.closed = true
		s.in.Close()
		_ = s.cmd.Process.Kill()
		_ = s.cmd.Wait()
		if ctx.Err() != nil {
			return Report{}, ctx.Err()
		}
		return Report{}, err
	}
	return r, nil
}

func (s *Session) check(version int, text string, cursor *Position) (Report, error) {
	doc := object{"uri": s.uri, "version": version}
	var err error
	if s.version == 0 {
		doc["languageId"] = "lean4"
		doc["text"] = text
		err = s.notify("textDocument/didOpen", object{"textDocument": doc})
	} else {
		err = s.notify("textDocument/didChange", object{"textDocument": doc, "contentChanges": []object{{"text": text}}})
	}
	if err != nil {
		return Report{}, err
	}
	s.version = version
	s.report = Report{Version: version, Diagnostics: []Diagnostic{}}
	_, err = s.request("textDocument/waitForDiagnostics", object{"uri": s.uri, "version": version})
	if err != nil {
		return Report{}, err
	}
	if cursor != nil {
		s.report.Goals, err = s.request("$/lean/plainGoal", object{"textDocument": object{"uri": s.uri}, "position": cursor})
	}
	return s.report, err
}

func (s *Session) send(m object) error {
	m["jsonrpc"] = "2.0"
	b, err := json.Marshal(m)
	if err != nil {
		return err
	}
	_, err = fmt.Fprintf(s.in, "Content-Length: %d\r\n\r\n%s", len(b), b)
	return err
}

func (s *Session) notify(method string, params object) error {
	return s.send(object{"method": method, "params": params})
}

func readFrame(r *bufio.Reader) ([]byte, error) {
	size := -1
	for n := 0; ; n++ {
		line, err := r.ReadSlice('\n')
		if err != nil {
			return nil, err
		}
		if n > 16 {
			return nil, errors.New("too many LSP headers")
		}
		if string(line) == "\r\n" {
			break
		}
		if v, ok := strings.CutPrefix(string(line), "Content-Length:"); ok {
			if size != -1 {
				return nil, errors.New("duplicate length")
			}
			size, err = strconv.Atoi(strings.TrimSpace(v))
			if err != nil {
				return nil, err
			}
		}
	}
	if size <= 0 || size > 16<<20 {
		return nil, fmt.Errorf("invalid LSP length %d", size)
	}
	b := make([]byte, size)
	_, err := io.ReadFull(r, b)
	return b, err
}

func (s *Session) request(method string, params object) (json.RawMessage, error) {
	s.id++
	if err := s.send(object{"id": s.id, "method": method, "params": params}); err != nil {
		return nil, err
	}
	for {
		b, err := readFrame(s.out)
		if err != nil {
			return nil, fmt.Errorf("%s: %w", method, err)
		}
		var m struct {
			ID     json.RawMessage
			Method string
			Params struct {
				URI         string
				Version     int
				Diagnostics []Diagnostic
			}
			Result, Error json.RawMessage
		}
		if err := json.Unmarshal(b, &m); err != nil {
			return nil, err
		}
		if m.Method != "" {
			if m.ID != nil {
				if err := s.send(object{"id": m.ID, "error": object{"code": -32601, "message": "unsupported client request"}}); err != nil {
					return nil, err
				}
			} else if m.Method == "textDocument/publishDiagnostics" && m.Params.URI == s.uri && m.Params.Version == s.version {
				s.report.Diagnostics = m.Params.Diagnostics
			}
			continue
		}
		if string(m.ID) != strconv.Itoa(s.id) || m.Error != nil || m.Result == nil {
			return nil, fmt.Errorf("%s: unexpected response %.512s", method, b)
		}
		return m.Result, nil
	}
}
