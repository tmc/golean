package lean

import (
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"sync"
	"unsafe"

	"github.com/ebitengine/purego"
	"github.com/tmc/golean/liblean"
)

// ErrInitialized is returned by Initialize after its first call: the Lean
// runtime accepts module initializers only once per process.
var ErrInitialized = errors.New("lean: runtime already initialized")

var (
	mu          sync.Mutex
	shared      uintptr // libleanshared handle
	initialized bool
	initErr     error // terminal failure after entering the runtime

	initRuntime   func()
	initInit      func(uint8) Object
	ioErrToString func(Object) Object
)

// Load opens libleanshared. With an empty path it uses LEAN_LIB_PATH, or
// else asks the lean on PATH for its library directory.
//
// Load does not start the runtime; call Initialize for that.
func Load(path string) error {
	mu.Lock()
	defer mu.Unlock()
	if shared != 0 {
		if path != "" {
			return liblean.Load(path)
		}
		return nil
	}
	if path == "" {
		p, err := findLibrary()
		if err != nil {
			return err
		}
		path = p
	}
	if err := liblean.Load(path); err != nil {
		return fmt.Errorf("lean: %w", err)
	}
	h, err := purego.Dlopen(path, purego.RTLD_NOW|purego.RTLD_GLOBAL)
	if err != nil {
		return fmt.Errorf("lean: open %s: %w", path, err)
	}
	// These are not declared in lean.h: Lean's emitted C declares the
	// first two itself, and lean_io_error_to_string is an @[export]
	// function of Lean's core library.
	for _, s := range []struct {
		fn   any
		name string
	}{
		{&initRuntime, "lean_initialize_runtime_module"},
		{&initInit, "initialize_Init"},
		{&ioErrToString, "lean_io_error_to_string"},
	} {
		if err := register(h, s.fn, s.name); err != nil {
			// Release only our reference. liblean owns its own handle.
			return errors.Join(err, purego.Dlclose(h))
		}
	}
	shared = h
	return nil
}

func findLibrary() (string, error) {
	if p := os.Getenv("LEAN_LIB_PATH"); p != "" {
		return p, nil
	}
	out, err := exec.Command("lean", "--print-libdir").Output()
	if err != nil {
		return "", fmt.Errorf("lean: locate libleanshared: set LEAN_LIB_PATH or put lean on PATH: %w", err)
	}
	name := "libleanshared.so"
	if runtime.GOOS == "darwin" {
		name = "libleanshared.dylib"
	}
	return filepath.Join(strings.TrimSpace(string(out)), name), nil
}

// SyscallN marks its variadic arguments as escaping. Scalar calls never
// pass Go pointers, so a borrowed argument vector can be reused on return.
var scalarArgs = sync.Pool{New: func() any { return new([5]uintptr) }}

func callScalar(addr uintptr, values ...uint64) uint64 {
	args := scalarArgs.Get().(*[5]uintptr)
	for i, v := range values {
		args[i] = uintptr(v)
	}
	r, _, _ := purego.SyscallN(addr, args[:len(values)]...)
	scalarArgs.Put(args)
	return uint64(r)
}

func register(h uintptr, fn any, name string) error {
	addr, err := purego.Dlsym(h, name)
	if err != nil {
		return fmt.Errorf("lean: symbol %s: %w", name, err)
	}
	// Scalar exports have no object or pointer lifetimes to manage. Avoid
	// reflect.MakeFunc on the common word-sized signatures.
	if unsafe.Sizeof(uintptr(0)) == 8 {
		switch f := fn.(type) {
		case *func(uint64) uint64:
			*f = func(a uint64) uint64 { return callScalar(addr, a) }
			return nil
		case *func(uint64, uint64) uint64:
			*f = func(a, b uint64) uint64 { return callScalar(addr, a, b) }
			return nil
		case *func(uint64, uint64, uint64) uint64:
			*f = func(a, b, c uint64) uint64 { return callScalar(addr, a, b, c) }
			return nil
		case *func(uint64, uint64, uint64, uint64) uint64:
			*f = func(a, b, c, d uint64) uint64 { return callScalar(addr, a, b, c, d) }
			return nil
		case *func(uint64, uint64, uint64, uint64, uint64) uint64:
			*f = func(a, b, c, d, e uint64) uint64 { return callScalar(addr, a, b, c, d, e) }
			return nil
		}
	}
	purego.RegisterFunc(fn, addr)
	return nil
}

// A Library is a shared library of compiled Lean code, such as one built
// from a Lean package with lean -c and leanc -shared -DLEAN_EXPORTING.
type Library struct {
	path   string
	handle uintptr
}

// Open opens the Lean shared library at path. It calls Load first if
// libleanshared is not open yet. Bound functions may outlive the Library,
// so a successful load keeps the library open for the life of the process.
func Open(path string) (*Library, error) {
	if err := Load(""); err != nil {
		return nil, err
	}
	h, err := purego.Dlopen(path, purego.RTLD_NOW|purego.RTLD_GLOBAL)
	if err != nil {
		return nil, fmt.Errorf("lean: open %s: %w", path, err)
	}
	return &Library{path: path, handle: h}, nil
}

// Func binds the C function named name in l to fptr, a pointer to a Go
// function variable, as purego.RegisterLibFunc does. Functions declared
// with @[export name] in Lean have exactly that C name.
func (l *Library) Func(fptr any, name string) error {
	return register(l.handle, fptr, name)
}

// A Module names a Lean module compiled into a Library. Initialize runs
// its initializer, initialize_<Name>; the name of module Foo.Bar is
// "Foo_Bar".
type Module struct {
	Library *Library
	Name    string
}

// Initialize starts the Lean runtime and runs the initializer of each
// module. It must be called once, before calling any Lean code, with
// every module the process will use: Lean rejects module initialization
// after the first call. It also starts Lean's task manager.
//
// Initialize fails if the loaded runtime is not the release whose headers
// liblean was generated from. Invalid module bindings can be corrected
// before startup. Once startup begins, a failure is permanent. Further
// calls to Initialize or Version return that failure. Use a fresh process.
func Initialize(mods ...Module) error {
	if err := Load(""); err != nil {
		return err
	}
	mu.Lock()
	defer mu.Unlock()
	if initialized {
		return ErrInitialized
	}
	if initErr != nil {
		return initErr
	}
	// Resolve every entry point before making irreversible runtime changes.
	inits := make([]func(uint8) Object, len(mods))
	for i, m := range mods {
		if m.Library == nil || m.Library.handle == 0 || m.Name == "" {
			return fmt.Errorf("lean: invalid module %d", i)
		}
		if err := m.Library.Func(&inits[i], "initialize_"+m.Name); err != nil {
			return err
		}
	}
	initErr = errors.New("lean: runtime initialization interrupted")
	if err := initialize(mods, inits); err != nil {
		initErr = fmt.Errorf("lean: runtime initialization failed: %w", err)
		return initErr
	}
	initErr = nil
	initialized = true
	return nil
}

func initialize(mods []Module, inits []func(uint8) Object) error {
	initRuntime()
	if err := ioResult(initInit(1)); err != nil {
		return fmt.Errorf("lean: initialize Init: %w", err)
	}
	v, err := versionLocked()
	if err != nil {
		return err
	}
	if err := checkVersion(v); err != nil {
		return err
	}
	for i, m := range mods {
		if err := ioResult(inits[i](1)); err != nil {
			return fmt.Errorf("lean: initialize %s: %w", m.Name, err)
		}
	}
	if err := liblean.IoMarkEndInitialization(); err != nil {
		return err
	}
	return liblean.InitTaskManager()
}

// Version returns the version of the loaded Lean runtime, such as
// "4.37.1". It is valid only after Initialize.
func Version() (string, error) {
	mu.Lock()
	defer mu.Unlock()
	if initErr != nil {
		return "", initErr
	}
	if !initialized {
		return "", errors.New("lean: Version before Initialize")
	}
	return versionLocked()
}

// versionLocked reads Lean.versionString, a String constant that
// initialize_Init sets. lean.h's version functions are inline and report
// the version a caller was compiled against, not the one loaded.
func versionLocked() (string, error) {
	addr, err := purego.Dlsym(shared, "l_Lean_versionString")
	if err != nil {
		return "", fmt.Errorf("lean: runtime version: %w", err)
	}
	o := *(*Object)(*(*unsafe.Pointer)(unsafe.Pointer(&addr)))
	if o == 0 || IsScalar(o) || Tag(o) != TagString {
		return "", errors.New("lean: runtime version is not initialized")
	}
	return String(o), nil
}

// An Error is a Lean IO.Error, as an IO result carries it.
type Error struct {
	Message string
}

func (e *Error) Error() string { return e.Message }

// IOResult returns the value of the IO result r, which it consumes, or the
// error r carries. The caller owns the returned value.
func IOResult(r Object) (Object, error) {
	if Tag(r) == 0 {
		v := Field(r, 0)
		Inc(v)
		Dec(r)
		return v, nil
	}
	return 0, ioError(r)
}

func ioResult(r Object) error {
	v, err := IOResult(r)
	if err == nil {
		Dec(v)
	}
	return err
}

func ioError(r Object) error {
	e := Field(r, 0)
	Inc(e)
	Dec(r)
	s := ioErrToString(e) // consumes e
	defer Dec(s)
	return &Error{Message: String(s)}
}

// checkVersion reports an error unless v, the runtime's Lean version, is
// exactly the release the bindings were generated from. Object layouts and
// exported functions change between releases, including release
// candidates and patch releases.
func checkVersion(v string) error {
	if want := strings.TrimPrefix(liblean.HeaderRelease, "v"); v != want {
		return fmt.Errorf("lean: runtime is Lean %q, bindings are for %s", v, want)
	}
	return nil
}
