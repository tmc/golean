package lean_test

import (
	"bufio"
	"bytes"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
	"sync"
	"syscall"
	"testing"

	"github.com/tmc/golean"
	"github.com/tmc/golean/liblean"
)

// The probe library's exported functions, bound by setup.
var (
	add        func(uint64, uint64) uint64
	mulAdd     func(uint64, uint64, uint64) uint64
	four       func(uint64, uint64, uint64, uint64) uint64
	five       func(uint64, uint64, uint64, uint64, uint64) uint64
	sumSquares func(uint64) uint64
	greet      func(lean.Object) lean.Object
	strLength  func(lean.Object) uint64
	fact       func(lean.Object) lean.Object
	natRepr    func(lean.Object) lean.Object
	getAt      func(lean.Object, lean.Object) lean.Object
	pair       func(lean.Object, lean.Object) lean.Object
	sayIO      func(uint32) lean.Object
	throwIO    func(lean.Object) lean.Object
	check      func(lean.Object) lean.Object
)

// buildDir and cbBuildDir hold the probe and callback libraries built once per
// test binary; TestMain removes them.
var (
	buildDir   string
	cbBuildDir string
)

func TestMain(m *testing.M) {
	code := m.Run()
	if buildDir != "" {
		os.RemoveAll(buildDir)
	}
	if cbBuildDir != "" {
		os.RemoveAll(cbBuildDir)
	}
	os.Exit(code)
}

// setup builds testdata/Probe.lean into a shared library with the lean
// toolchain on PATH, loads it and initializes the runtime once for the
// whole test binary, as Lean requires.
var setup = sync.OnceValue(func() error {
	if _, err := exec.LookPath("lean"); err != nil {
		return errSkip
	}
	dir, err := os.MkdirTemp("", "leantest")
	if err != nil {
		return err
	}
	buildDir = dir
	c := filepath.Join(dir, "Probe.c")
	lib := filepath.Join(dir, "libprobe"+libSuffix())
	// Lean names a module by its path from the working directory, and its
	// initializer after the module: run in testdata to get initialize_Probe.
	compile := exec.Command("lean", "-c", c, "Probe.lean")
	compile.Dir = "testdata"
	if out, err := compile.CombinedOutput(); err != nil {
		return errors.New("lean -c: " + err.Error() + "\n" + string(out))
	}
	libdir, err := leanOutput("--print-libdir")
	if err != nil {
		return err
	}
	// leanc builds with hidden visibility; LEAN_EXPORTING makes @[export]
	// functions visible in the shared library. The rpath lets the dynamic
	// loader find the toolchain libraries leanc links against.
	cmd := exec.Command("leanc", "-DLEAN_EXPORTING", "-fPIC", "-shared", "-o", lib, c,
		"-L"+libdir, "-lleanshared", "-Wl,-rpath,"+libdir)
	if out, err := cmd.CombinedOutput(); err != nil {
		return errors.New("leanc: " + err.Error() + "\n" + string(out))
	}

	l, err := lean.Open(lib)
	if err != nil {
		return err
	}
	for _, f := range []struct {
		fn   any
		name string
	}{
		{&add, "probe_add"},
		{&mulAdd, "probe_mul_add"},
		{&four, "probe_four"},
		{&five, "probe_five"},
		{&sumSquares, "probe_sum_squares"},
		{&greet, "probe_greet"},
		{&strLength, "probe_length"},
		{&fact, "probe_fact"},
		{&natRepr, "probe_nat_repr"},
		{&getAt, "probe_get"},
		{&pair, "probe_pair"},
		{&sayIO, "probe_io"},
		{&throwIO, "probe_throw"},
		{&check, "probe_check"},
	} {
		if err := l.Func(f.fn, f.name); err != nil {
			return err
		}
	}
	if err := lean.Initialize(lean.Module{Library: l, Name: "Probe"}); err != nil {
		return err
	}
	// Panics in the probe are expected; keep their backtraces out of the log.
	return liblean.SetPanicMessages(false)
})

var errSkip = errors.New("lean toolchain not on PATH")

func need(t testing.TB) {
	t.Helper()
	if testing.Short() {
		t.Skip("short: builds the native Lean probe")
	}
	if err := setup(); err == errSkip {
		t.Skip(err)
	} else if err != nil {
		t.Fatal(err)
	}
}

func libSuffix() string {
	if runtime.GOOS == "darwin" {
		return ".dylib"
	}
	return ".so"
}

func leanOutput(arg string) (string, error) {
	out, err := exec.Command("lean", arg).Output()
	return strings.TrimSpace(string(out)), err
}

func newString(t testing.TB, s string) lean.Object {
	t.Helper()
	o, err := lean.NewString(s)
	if err != nil {
		t.Fatal(err)
	}
	return o
}

func TestBox(t *testing.T) {
	for _, n := range []uint64{0, 1, 42, 1<<63 - 1} {
		o := lean.Box(n)
		if !lean.IsScalar(o) || lean.Unbox(o) != n {
			t.Errorf("Unbox(Box(%d)) = %d, scalar %v", n, lean.Unbox(o), lean.IsScalar(o))
		}
	}
}

func TestLayout(t *testing.T) {
	if _, err := exec.LookPath("cc"); err != nil {
		t.Skip("cc not on PATH")
	}
	need(t)
	prefix, err := leanOutput("--print-prefix")
	if err != nil {
		t.Fatal(err)
	}
	bin := filepath.Join(t.TempDir(), "layout")
	cmd := exec.Command("cc", "-I", filepath.Join(prefix, "include"), "-o", bin, "testdata/layout.c")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("cc: %v\n%s", err, out)
	}
	out, err := exec.Command(bin).Output()
	if err != nil {
		t.Fatal(err)
	}
	got := map[string]uint64{}
	sc := bufio.NewScanner(bytes.NewReader(out))
	for sc.Scan() {
		k, v, _ := strings.Cut(sc.Text(), " ")
		n, err := strconv.ParseUint(v, 10, 64)
		if err != nil {
			t.Fatal(err)
		}
		got[k] = n
	}
	for k, want := range lean.LayoutFacts() {
		if got[k] != want {
			t.Errorf("%s = %d in C, %d in Go", k, got[k], want)
		}
	}
}

func TestVersion(t *testing.T) {
	need(t)
	v, err := lean.Version()
	if err != nil {
		t.Fatal(err)
	}
	if want := strings.TrimPrefix(liblean.HeaderRelease, "v"); v != want {
		t.Fatalf("Version = %q, want %q", v, want)
	}
	if err := lean.Initialize(); err != lean.ErrInitialized {
		t.Fatalf("second Initialize = %v, want ErrInitialized", err)
	}
}

func TestCheckVersion(t *testing.T) {
	want := strings.TrimPrefix(liblean.HeaderRelease, "v")
	if err := lean.CheckVersion(want); err != nil {
		t.Errorf("CheckVersion(%q) = %v", want, err)
	}
	for _, v := range []string{"", "0.0.0", want + ".1", want + "-rc1", "v" + want, strings.TrimSuffix(want, filepath.Ext(want))} {
		if err := lean.CheckVersion(v); err == nil {
			t.Errorf("CheckVersion(%q) accepted a different release", v)
		}
	}
}

func TestScalars(t *testing.T) {
	need(t)
	if got := add(40, 2); got != 42 {
		t.Fatalf("add = %d", got)
	}
	var want uint64
	for i := uint64(0); i < 100_000; i++ {
		want += i * i
	}
	if got := sumSquares(100_000); got != want {
		t.Fatalf("sumSquares = %d, want %d", got, want)
	}
}

func TestString(t *testing.T) {
	need(t)
	for _, s := range []string{"", "go", "gö", "日本語"} {
		r := greet(newString(t, s)) // greet consumes its argument
		want := "hello, " + s + " (" + strconv.Itoa(len([]rune(s))) + " chars)"
		if got := lean.String(r); got != want {
			t.Errorf("greet(%q) = %q, want %q", s, got, want)
		}
		lean.Dec(r)
	}
	if _, err := lean.NewString("\xff"); err == nil {
		t.Error("NewString accepted invalid UTF-8")
	}
}

// TestOwnedArgument checks the calling convention of @[export] functions:
// each object argument is consumed, so a caller that keeps using an object
// adds a reference for every call.
func TestOwnedArgument(t *testing.T) {
	need(t)
	s := newString(t, "kept")
	defer lean.Dec(s)
	for range 3 {
		lean.Inc(s)
		if got := strLength(s); got != 4 {
			t.Fatalf("strLength = %d", got)
		}
	}
	if got := lean.String(s); got != "kept" {
		t.Fatalf("after three calls, s = %q", got)
	}
}

func TestNat(t *testing.T) {
	need(t)
	r := fact(lean.Box(20))
	if !lean.IsScalar(r) || lean.Unbox(r) != 2432902008176640000 {
		t.Fatalf("fact 20 = %#x", r)
	}
	big := fact(lean.Box(30))
	if lean.IsScalar(big) || lean.Tag(big) != lean.TagMPZ {
		t.Fatalf("fact 30 tag = %d, want TagMPZ", lean.Tag(big))
	}
	s := natRepr(big)
	defer lean.Dec(s)
	if got := lean.String(s); got != "265252859812191058636308480000000" {
		t.Fatalf("fact 30 = %s", got)
	}
}

func TestConstructor(t *testing.T) {
	need(t)
	p := pair(newString(t, "a"), newString(t, "b"))
	defer lean.Dec(p)
	if lean.Tag(p) != 0 {
		t.Fatalf("pair tag = %d", lean.Tag(p))
	}
	if a, b := lean.String(lean.Field(p, 0)), lean.String(lean.Field(p, 1)); a != "b" || b != "a" {
		t.Fatalf("pair = (%q, %q)", a, b)
	}
	defer func() {
		if recover() == nil {
			t.Error("Field out of range did not panic")
		}
	}()
	lean.Field(p, 2)
}

func TestPanicReturnsDefault(t *testing.T) {
	need(t)
	arr, err := liblean.MkArray(lean.Box(3), lean.Box(9)) // #[9, 9, 9]
	if err != nil {
		t.Fatal(err)
	}
	defer lean.Dec(arr)
	lean.Inc(arr)
	if got := getAt(arr, lean.Box(1)); lean.Unbox(got) != 9 {
		t.Fatalf("a[1] = %d", lean.Unbox(got))
	}
	// a[i]! panics out of bounds. Lean's handler returns the default value;
	// Go sees no error.
	lean.Inc(arr)
	if got := getAt(arr, lean.Box(5)); lean.Unbox(got) != 0 {
		t.Fatalf("a[5] = %d, want the default 0", lean.Unbox(got))
	}
}

func TestIOResult(t *testing.T) {
	need(t)
	v, err := lean.IOResult(sayIO(6))
	if err != nil || lean.Unbox(v) != 7 {
		t.Fatalf("sayIO = %d, %v", lean.Unbox(v), err)
	}
	_, err = lean.IOResult(throwIO(newString(t, "boom")))
	var e *lean.Error
	if !errors.As(err, &e) || e.Message != "lean error: boom" {
		t.Fatalf("throwIO error = %v", err)
	}
}

func TestGoSignalsSurvive(t *testing.T) {
	need(t)
	defer func() {
		if recover() == nil {
			t.Fatal("nil dereference did not panic")
		}
	}()
	var p *int
	_ = *p
}

func TestGoroutines(t *testing.T) {
	need(t)
	var wg sync.WaitGroup
	for range 16 {
		wg.Go(func() {
			for range 5000 {
				r := greet(newString(t, "x"))
				if lean.String(r) != "hello, x (1 chars)" {
					t.Error("bad greeting")
				}
				lean.Dec(r)
				runtime.Gosched()
			}
		})
	}
	wg.Wait()
}

// TestNoLeak checks that a million string round trips release what they
// allocate: the peak resident size must not grow with the iteration count.
func TestNoLeak(t *testing.T) {
	if testing.Short() {
		t.Skip("short")
	}
	need(t)
	round := func(n int) {
		for range n {
			s := newString(t, "leak check")
			lean.Inc(s)
			lean.Dec(s)
			lean.Dec(greet(s))
		}
	}
	round(100_000) // warm the allocator
	before := maxRSS(t)
	round(1_000_000)
	if grew := maxRSS(t) - before; grew > 16<<20 {
		t.Fatalf("peak RSS grew %d MB over 1M round trips", grew>>20)
	}
}

func maxRSS(t *testing.T) int64 {
	var ru syscall.Rusage
	if err := syscall.Getrusage(syscall.RUSAGE_SELF, &ru); err != nil {
		t.Fatal(err)
	}
	if runtime.GOOS == "darwin" {
		return ru.Maxrss // bytes
	}
	return ru.Maxrss << 10 // kilobytes
}

func TestElaborate(t *testing.T) {
	if testing.Short() {
		t.Skip("short: elaboration imports Init")
	}
	need(t)
	src := "theorem two_add (n : Nat) : n + 2 = 2 + n := by omega\n" +
		"theorem wrong : 1 = 2 := by decide\n" +
		"#eval (List.range 5).map (· * 3)\n"
	r, err := lean.IOResult(check(newString(t, src)))
	if err != nil {
		t.Fatal(err)
	}
	defer lean.Dec(r)
	out := lean.String(r)
	for _, want := range []string{"<go>:2:", "decide", "[0, 3, 6, 9, 12]"} {
		if !strings.Contains(out, want) {
			t.Errorf("messages lack %q:\n%s", want, out)
		}
	}
	if strings.Contains(out, "<go>:1:") {
		t.Errorf("valid theorem produced a message:\n%s", out)
	}
}

func BenchmarkAdd(b *testing.B) {
	need(b)
	for b.Loop() {
		add(1, 2)
	}
}

func BenchmarkGreet(b *testing.B) {
	need(b)
	for b.Loop() {
		s, _ := lean.NewString("x")
		lean.Dec(greet(s))
	}
}

// The translated inline embeds LEAN_PLATFORM_TARGET from version.h. A
// shared header revision alone cannot distinguish macOS from Linux.
func TestPlatformTarget(t *testing.T) {
	need(t)
	prefix, err := leanOutput("--print-prefix")
	if err != nil {
		t.Fatal(err)
	}
	data, err := os.ReadFile(filepath.Join(prefix, "include", "lean", "version.h"))
	if err != nil {
		t.Fatal(err)
	}
	var want string
	for line := range strings.SplitSeq(string(data), "\n") {
		if v, ok := strings.CutPrefix(line, "#define LEAN_PLATFORM_TARGET "); ok {
			want, err = strconv.Unquote(strings.TrimSpace(v))
			if err != nil {
				t.Fatal(err)
			}
		}
	}
	if want == "" {
		t.Fatal("missing LEAN_PLATFORM_TARGET")
	}
	target, err := liblean.SystemPlatformTarget(liblean.Box(0))
	if err != nil {
		t.Fatal(err)
	}
	defer lean.Dec(target)
	if got := lean.String(target); got != want {
		t.Fatalf("SystemPlatformTarget = %q, want %q", got, want)
	}
}

func TestInitializationFailure(t *testing.T) {
	if path := os.Getenv("GOLEAN_TEST_PROBE_LIBRARY"); path != "" {
		l, err := lean.Open(path)
		if err != nil {
			t.Fatal(err)
		}
		for _, m := range []lean.Module{{}, {Library: new(lean.Library), Name: "Probe"}, {Library: l, Name: "Absent"}} {
			if err := lean.Initialize(m); err == nil || errors.Is(err, lean.ErrInitialized) {
				t.Fatalf("invalid module: %v", err)
			}
		}
		err = lean.Initialize(lean.Module{Library: l, Name: "Probe"})
		if err == nil || !strings.Contains(err.Error(), "deliberate probe initialization failure") {
			t.Fatalf("Initialize = %v", err)
		}
		if next := lean.Initialize(); !errors.Is(next, err) {
			t.Fatalf("retry = %v", next)
		}
		if v, next := lean.Version(); v != "" || !errors.Is(next, err) {
			t.Fatalf("Version = %q, %v", v, next)
		}
		return
	}
	need(t)
	cmd := exec.CommandContext(t.Context(), os.Args[0], "-test.run=^TestInitializationFailure$")
	cmd.Env = append(os.Environ(), "GOLEAN_TEST_PROBE_LIBRARY="+filepath.Join(buildDir, "libprobe"+libSuffix()), "GOLEAN_TEST_FAIL_PROBE_INIT=1")
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
