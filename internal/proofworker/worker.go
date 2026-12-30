package proofworker

import (
	"bufio"
	"bytes"
	"context"
	"crypto/rand"
	"crypto/sha256"
	_ "embed"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/tmc/golean/internal/leanprobe"
	"github.com/tmc/golean/lake"
	"github.com/tmc/golean/toolchain"
)

//go:embed worker.lean
var workerSource []byte

// ErrBudgetExceeded indicates a worker response exceeded its byte budget.
var ErrBudgetExceeded = errors.New("worker budget exceeded")

// WorkerHash returns the SHA-256 digest of the embedded worker.lean script.
func WorkerHash() [32]byte {
	return sha256.Sum256(workerSource)
}

// Probe checks the proof worker without starting a session.
func Probe(ctx context.Context, tc toolchain.Toolchain) error {
	return leanprobe.Require(ctx, tc, "proof", workerSource)
}

// WorkerArgs prepares the lake command arguments to launch worker.lean (or its
// cached native binary when useCache is true) in either elaboration or
// kernel-only (loadExts := false) mode.
func WorkerArgs(ctx context.Context, tc toolchain.Toolchain, tmp string, useCache, kernelOnly bool) ([]string, error) {
	if err := Probe(ctx, tc); err != nil {
		return nil, err
	}
	var args []string
	if useCache && os.Getenv("GOLEAN_PROOFSTATE_CACHE") != "off" {
		buildCtx, cancel := context.WithTimeout(ctx, 2*time.Minute)
		exe, err := cachedWorker(buildCtx, tc, tmp)
		cancel()
		if err == nil {
			args = []string{"env", exe}
		}
	}
	if len(args) == 0 {
		if err := ctx.Err(); err != nil {
			return nil, err
		}
		path := filepath.Join(tmp, "Worker.lean")
		if err := os.WriteFile(path, workerSource, 0600); err != nil {
			return nil, err
		}
		args = []string{"env", "lean", "--run", path}
	}
	if kernelOnly {
		args = append(args, "--kernel")
	}
	return args, nil
}

type StderrBuffer struct {
	mu  sync.Mutex
	buf bytes.Buffer
}

func (b *StderrBuffer) Write(p []byte) (int, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	if b.buf.Len() < 64<<10 {
		b.buf.Write(p[:min(len(p), (64<<10)-b.buf.Len())])
	}
	return len(p), nil
}

func (b *StderrBuffer) String() string {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.buf.String()
}

// StartConfig configures launching a persistent Lean worker subprocess.
type StartConfig struct {
	Root       string
	Toolchain  toolchain.Toolchain
	TmpDir     string
	Modules    []string
	Options    map[string]string
	UseCache   bool
	KernelOnly bool
	MaxBytes   int
}

// Process manages one persistent Lean worker subprocess and its framed stdin/stdout RPC.
// Callers must serialize Exchange and Stop under an external mutex.
type Process struct {
	cmd     *exec.Cmd
	cancel  context.CancelFunc
	in      io.WriteCloser
	outFile *os.File
	out     *bufio.Reader
	stderr  *StderrBuffer
	dead    bool
}

// Start launches a persistent Lean worker and waits for the initial ping.
// Startup ctx bounds worker preparation and ping only; the worker process
// itself runs detached from ctx until Stop is called or a request cancels.
func Start(ctx context.Context, cfg StartConfig) (*Process, error) {
	args, err := WorkerArgs(ctx, cfg.Toolchain, cfg.TmpDir, cfg.UseCache, cfg.KernelOnly)
	if err != nil {
		return nil, fmt.Errorf("prepare worker: %w", err)
	}
	workerCtx, workerCancel := context.WithCancel(context.Background())
	cmd := lake.Command(workerCtx, cfg.Toolchain, cfg.Root, args...)
	cmd.Env = append(cmd.Env, "LEAN_ABORT_ON_PANIC=1")
	isolateProcessGroup(cmd)
	cmd.Cancel = func() error { killProcessGroup(cmd); return nil }
	cmd.WaitDelay = time.Second
	stderr := &StderrBuffer{}
	cmd.Stderr = stderr

	in, err := cmd.StdinPipe()
	if err != nil {
		workerCancel()
		return nil, fmt.Errorf("worker stdin pipe: %w", err)
	}
	pr, pw, err := os.Pipe()
	if err != nil {
		_ = in.Close()
		workerCancel()
		return nil, fmt.Errorf("worker stdout pipe: %w", err)
	}
	cmd.Stdout = pw

	if err := cmd.Start(); err != nil {
		_ = in.Close()
		_ = pr.Close()
		_ = pw.Close()
		workerCancel()
		return nil, fmt.Errorf("start worker: %w", err)
	}
	_ = pw.Close()

	p := &Process{
		cmd:     cmd,
		cancel:  workerCancel,
		in:      in,
		outFile: pr,
		out:     bufio.NewReaderSize(pr, 64<<10),
		stderr:  stderr,
	}

	optList := make([]OptionKV, 0, len(cfg.Options))
	for k, v := range cfg.Options {
		optList = append(optList, OptionKV{Key: k, Value: v})
	}
	slices.SortFunc(optList, func(a, b OptionKV) int { return strings.Compare(a.Key, b.Key) })

	if err := json.NewEncoder(p.in).Encode(struct {
		Modules []string   `json:"modules"`
		Options []OptionKV `json:"options,omitempty"`
	}{
		Modules: cfg.Modules,
		Options: optList,
	}); err != nil {
		p.Stop()
		return nil, fmt.Errorf("send worker init: %w", err)
	}

	startCtx := ctx
	if _, ok := startCtx.Deadline(); !ok {
		var cancel context.CancelFunc
		startCtx, cancel = context.WithTimeout(startCtx, 3*time.Minute)
		defer cancel()
	}
	maxBytes := cfg.MaxBytes
	if maxBytes <= 0 {
		maxBytes = 16 << 20
	}
	var pong struct {
		OK    bool   `json:"ok"`
		Error string `json:"error"`
	}
	if err := p.Exchange(startCtx, maxBytes, map[string]any{"cmd": "ping"}, &pong); err != nil {
		msg := strings.TrimSpace(stderr.String())
		if msg != "" {
			return nil, fmt.Errorf("open worker: %w: %s", err, msg)
		}
		return nil, fmt.Errorf("open worker: %w", err)
	}
	if !pong.OK {
		p.Stop()
		return nil, fmt.Errorf("open worker: %s", pong.Error)
	}
	return p, nil
}

// Dead reports whether the worker process has been stopped or killed.
func (p *Process) Dead() bool {
	return p == nil || p.dead || p.cmd == nil
}

// Stderr returns up to 64 KiB of stderr output captured from the worker.
func (p *Process) Stderr() string {
	if p == nil || p.stderr == nil {
		return ""
	}
	return p.stderr.String()
}

// Stop terminates the worker process group and closes its pipes.
func (p *Process) Stop() {
	if p == nil {
		return
	}
	p.dead = true
	if p.cancel != nil {
		p.cancel()
		p.cancel = nil
	}
	if p.cmd != nil {
		killProcessGroup(p.cmd)
	}
	if p.in != nil {
		_ = p.in.Close()
		p.in = nil
	}
	if p.cmd != nil {
		_ = p.cmd.Wait()
		p.cmd = nil
	}
	if p.outFile != nil {
		_ = p.outFile.Close()
		p.outFile = nil
	}
	p.out = nil
}

// Exchange sends one framed JSON request and decodes the matching nonce reply.
// On transport, cancellation, framing, or budget errors, Exchange stops the
// worker process so no delayed reply can leak into later requests.
func (p *Process) Exchange(ctx context.Context, maxBytes int, payload map[string]any, dst any) error {
	if p.Dead() {
		return errors.New("worker is stopped")
	}
	if maxBytes <= 0 {
		maxBytes = 16 << 20
	}
	if err := ctx.Err(); err != nil {
		return err
	}
	nonce := rand.Text()
	payload["nonce"] = nonce

	cmd := p.cmd
	done := make(chan struct{})
	canceled := make(chan struct{})
	stop := context.AfterFunc(ctx, func() {
		defer close(canceled)
		killProcessGroup(cmd)
	})

	encodeErr := json.NewEncoder(p.in).Encode(payload)
	var line []byte
	var readErr error
	if encodeErr == nil {
		line, readErr = ReadLineBounded(p.out, maxBytes)
	}

	close(done)
	if !stop() {
		<-canceled
		p.Stop()
		return ctx.Err()
	}

	if encodeErr != nil {
		p.Stop()
		return fmt.Errorf("write worker request: %w", encodeErr)
	}
	if readErr != nil {
		p.Stop()
		if errors.Is(readErr, ErrBudgetExceeded) {
			return readErr
		}
		return fmt.Errorf("read worker response: %w", readErr)
	}

	body, ok := bytes.CutPrefix(line, []byte(nonce+" "))
	if !ok {
		p.Stop()
		return fmt.Errorf("unexpected worker response framing")
	}
	if err := json.Unmarshal(body, dst); err != nil {
		p.Stop()
		return fmt.Errorf("decode worker response: %w", err)
	}
	return nil
}

// ReadLineBounded reads one newline-terminated line up to maxBytes.
func ReadLineBounded(r *bufio.Reader, maxBytes int) ([]byte, error) {
	var buf []byte
	for {
		chunk, err := r.ReadSlice('\n')
		if len(buf)+len(chunk) > maxBytes {
			return nil, fmt.Errorf("worker response exceeds %d bytes: %w", maxBytes, ErrBudgetExceeded)
		}
		buf = append(buf, chunk...)
		if err == nil {
			return buf, nil
		}
		if errors.Is(err, bufio.ErrBufferFull) {
			continue
		}
		return nil, err
	}
}
