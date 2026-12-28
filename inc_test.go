package lean

import (
	"bytes"
	"fmt"
	"os/exec"
	"path/filepath"
	"runtime"
	"testing"
	"unsafe"
)

// TestIncHeader compares Go to the inline C operation in the selected header.
// Use a pinned, aligned synthetic header. Neither side allocates a Lean value.
func TestIncHeader(t *testing.T) {
	if testing.Short() {
		t.Skip("short: compiles the C header oracle")
	}
	prefix, err := exec.Command("lean", "--print-prefix").Output()
	if err != nil {
		t.Fatal(err)
	}
	exe := filepath.Join(t.TempDir(), "inc")
	include := filepath.Join(string(bytes.TrimSpace(prefix)), "include")
	if out, err := exec.Command("cc", "-std=c11", "-O2", "-I", include, "-o", exe, "testdata/inc.c").CombinedOutput(); err != nil {
		t.Fatalf("compile oracle: %v\n%s", err, out)
	}
	data, err := exec.Command(exe).Output()
	if err != nil {
		t.Fatal(err)
	}
	var pin runtime.Pinner
	defer pin.Unpin()
	h := new(uint64)
	pin.Pin(h)
	rc := (*int32)(unsafe.Pointer(h))
	input := bytes.NewReader(data)
	for i := 0; i < 9; i++ {
		var before, want int32
		if _, err := fmt.Fscanln(input, &before, &want); err != nil {
			t.Fatal(err)
		}
		*rc = before
		Inc(Object(uintptr(unsafe.Pointer(h))))
		if got := *rc; got != want {
			t.Errorf("Inc(%d) = %d, C wants %d", before, got, want)
		}
	}
	if input.Len() != 0 {
		t.Fatalf("extra rows in oracle output: %q", data)
	}
}
