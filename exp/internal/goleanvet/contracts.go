package goleanvet

import (
	"fmt"
	"path/filepath"
	"slices"

	"github.com/tmc/golean/exp/internal/vet"
)

// Include unlisted exports even when the caller pins some bridge files.
func bridgeInputs(root string, explicit []string, m *Manifest) ([]string, map[string]BridgeContract, error) {
	var contracts map[string]BridgeContract
	paths := slices.Clone(explicit)
	if m != nil && len(m.Bridges) > 0 {
		contracts = make(map[string]BridgeContract)
		for _, c := range m.Bridges {
			if c.LeanFile == "" {
				return nil, nil, fmt.Errorf("missing lean_file in bridge contract")
			}
			p, err := bridgePath(c.LeanFile)
			if err != nil {
				return nil, nil, err
			}
			if _, ok := contracts[p]; ok {
				return nil, nil, fmt.Errorf("duplicate contract for %s", p)
			}
			contracts[p] = c
			paths = append(paths, p)
		}
	}
	if len(explicit) == 0 || contracts != nil {
		found, err := findLeanBridgeFiles(root)
		if err != nil {
			return nil, nil, err
		}
		paths = append(paths, found...)
	}
	for i, p := range paths {
		abs, err := bridgePath(p)
		if err != nil {
			return nil, nil, err
		}
		paths[i] = abs
	}
	slices.Sort(paths)
	return slices.Compact(paths), contracts, nil
}

func bridgePath(p string) (string, error) {
	abs, err := filepath.Abs(p)
	if err != nil {
		return "", err
	}
	return filepath.EvalSymlinks(abs)
}

func (s *leanBridgeSpec) compare(c BridgeContract) []vet.Diagnostic {
	var ds []vet.Diagnostic
	compare := func(kind string, want []string, got map[string]int) {
		if want == nil && kind != "export" {
			return
		}
		mismatch := func(key, msg string) {
			ds = append(ds, vet.Diagnostic{Rule: "wire-parity", Severity: vet.SeverityError, File: s.file, Line: got[key], Symbol: key, Message: fmt.Sprintf("%s %q %s", kind, key, msg)})
		}
		for _, key := range want {
			if _, ok := got[key]; !ok {
				mismatch(key, "declared in manifest but missing from Lean bridge")
			}
		}
		for key := range got {
			if !slices.Contains(want, key) {
				mismatch(key, "omitted from bridge manifest")
			}
		}
	}
	exports := map[string]int{}
	for _, k := range s.exports {
		exports[k] = 0
	}
	compare("export", c.Exports, exports)
	compare("tag", c.WireTags, s.tags)
	compare("subkind", c.WireSubkinds, s.subkinds)
	compare("verdict", c.Verdicts, s.verdicts)
	return ds
}
