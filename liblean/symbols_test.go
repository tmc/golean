package liblean

import (
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// TestSymbols checks that libleanshared exports every function this
// package binds, as surface.json lists them.
func TestSymbols(t *testing.T) {
	path := os.Getenv("LEAN_LIB_PATH")
	if path == "" {
		out, err := exec.Command("lean", "--print-libdir").Output()
		if err != nil {
			t.Skip("lean not on PATH and LEAN_LIB_PATH unset")
		}
		name := "libleanshared.so"
		if runtime.GOOS == "darwin" {
			name = "libleanshared.dylib"
		}
		path = filepath.Join(strings.TrimSpace(string(out)), name)
	}
	if list := os.Getenv("GOLEAN_UNAVAILABLE"); list != "" {
		h, err := openDynamicLibrary(path)
		if err != nil {
			t.Fatal(err)
		}
		defer closeLibrary(h)
		for _, sym := range strings.Split(list, ",") {
			if ptr, err := lookupLibrarySymbol(h, sym); err == nil && ptr != 0 {
				t.Errorf("excluded symbol %s now resolves", sym)
			}
		}
	}
	if err := Load(path); err != nil {
		t.Fatal(err)
	}
	data, err := os.ReadFile("surface.json")
	if err != nil {
		t.Fatal(err)
	}
	var surface struct{ Bound []string }
	if err := json.Unmarshal(data, &surface); err != nil {
		t.Fatal(err)
	}
	if len(surface.Bound) == 0 {
		t.Fatal("surface.json lists no bound functions")
	}
	for _, name := range surface.Bound {
		if !Has(name) {
			t.Errorf("libleanshared does not export %s", name)
		}
	}
}
