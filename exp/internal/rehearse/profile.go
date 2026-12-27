package rehearse

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"runtime"
	"slices"
	"strings"

	"github.com/tmc/golean/toolchain"
)

var exactReleaseRE = regexp.MustCompile(`^v4\.[0-9]+\.[0-9]+(-rc[0-9]+)?$`)

// IsExactRelease reports whether label matches an exact Lean 4 release tag
// (for example, "v4.36.0" or "v4.37.1-rc1").
func IsExactRelease(label string) bool {
	return exactReleaseRE.MatchString(label)
}

// ToolchainOrigin describes how a local Lean toolchain profile was sourced.
type ToolchainOrigin string

const (
	OriginEmbedded            ToolchainOrigin = "embedded"
	OriginEmbeddedSubprocess  ToolchainOrigin = "embedded-subprocess"
	OriginCandidateUnembedded ToolchainOrigin = "candidate-unembedded"
	OriginExplicitProfile     ToolchainOrigin = "explicit-profile"
	OriginMissing             ToolchainOrigin = "missing"
)

// ToolchainSide records resolved metadata for one side (-from or -to).
type ToolchainSide struct {
	Label            string            `json:"label"`
	Origin           ToolchainOrigin   `json:"origin"`
	ProfilePath      string            `json:"profilePath,omitempty"`
	Root             string            `json:"root,omitempty"`
	Installed        bool              `json:"installed"`
	NativeCapable    bool              `json:"nativeCapable"`
	Profile          toolchain.Profile `json:"profile,omitempty"`
	RuntimePath      string            `json:"runtimePath,omitempty"`
	RuntimeSHA256    string            `json:"runtimeSHA256,omitempty"`
	RuntimeQualified bool              `json:"runtimeQualified"`
	RuntimeNote      string            `json:"runtimeNote,omitempty"`
	Error            string            `json:"error,omitempty"`
}

// HeaderDiff records the SHA-256 comparison for one Lean C header.
type HeaderDiff struct {
	Header     string `json:"header"`
	FromSHA256 string `json:"fromSHA256,omitempty"`
	ToSHA256   string `json:"toSHA256,omitempty"`
	Changed    bool   `json:"changed"`
}

// ProfileDiff captures structured metadata differences between two profiles.
type ProfileDiff struct {
	ReleaseChanged     bool         `json:"releaseChanged"`
	RevisionChanged    bool         `json:"revisionChanged"`
	LakeChanged        bool         `json:"lakeChanged"`
	PlatformChanged    bool         `json:"platformChanged"`
	CounterChanged     bool         `json:"counterChanged"`
	FromCounter        string       `json:"fromCounter"`
	ToCounter          string       `json:"toCounter"`
	HeaderDiffs        []HeaderDiff `json:"headerDiffs,omitempty"`
	RetireAdded        []string     `json:"retireAdded,omitempty"`
	RetireRemoved      []string     `json:"retireRemoved,omitempty"`
	UnavailableAdded   []string     `json:"unavailableAdded,omitempty"`
	UnavailableRemoved []string     `json:"unavailableRemoved,omitempty"`
}

// HasAnyChange reports whether any field of d changed between from and to.
func (d ProfileDiff) HasAnyChange() bool {
	if d.ReleaseChanged || d.RevisionChanged || d.LakeChanged || d.PlatformChanged || d.CounterChanged {
		return true
	}
	if len(d.RetireAdded) > 0 || len(d.RetireRemoved) > 0 || len(d.UnavailableAdded) > 0 || len(d.UnavailableRemoved) > 0 {
		return true
	}
	for _, h := range d.HeaderDiffs {
		if h.Changed {
			return true
		}
	}
	return false
}

// ProfileComparison holds Phase 1 resolution and profile diff data.
type ProfileComparison struct {
	From            ToolchainSide `json:"from"`
	To              ToolchainSide `json:"to"`
	Diff            *ProfileDiff  `json:"diff,omitempty"`
	LocalCandidates []string      `json:"localCandidates,omitempty"`
}

// LoadCandidateProfile strictly parses a candidate toolchain profile JSON file,
// rejecting unknown fields and trailing data.
func LoadCandidateProfile(path string) (toolchain.Profile, error) {
	var want toolchain.Profile
	data, err := os.ReadFile(path)
	if err != nil {
		return want, fmt.Errorf("read profile %s: %w", path, err)
	}
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	if err := dec.Decode(&want); err != nil {
		return want, fmt.Errorf("decode profile %s: %w", path, err)
	}
	if dec.Decode(new(any)) != io.EOF {
		return want, fmt.Errorf("trailing data in profile %s", path)
	}
	if !IsExactRelease(want.Release) {
		return want, fmt.Errorf("profile %s: invalid release %q", path, want.Release)
	}
	return want, nil
}

// DiffProfiles computes a deterministic diff between two toolchain profiles.
func DiffProfiles(from, to toolchain.Profile) ProfileDiff {
	fromCounter := normalizeCounterModel(from.Counter)
	toCounter := normalizeCounterModel(to.Counter)

	headerSet := make(map[string]struct{}, len(from.Headers)+len(to.Headers))
	for h := range from.Headers {
		headerSet[h] = struct{}{}
	}
	for h := range to.Headers {
		headerSet[h] = struct{}{}
	}
	headers := make([]string, 0, len(headerSet))
	for h := range headerSet {
		headers = append(headers, h)
	}
	slices.Sort(headers)

	hDiffs := make([]HeaderDiff, 0, len(headers))
	for _, h := range headers {
		fSum := from.Headers[h]
		tSum := to.Headers[h]
		hDiffs = append(hDiffs, HeaderDiff{
			Header:     h,
			FromSHA256: fSum,
			ToSHA256:   tSum,
			Changed:    fSum != tSum,
		})
	}

	return ProfileDiff{
		ReleaseChanged:     from.Release != to.Release,
		RevisionChanged:    from.Revision != to.Revision,
		LakeChanged:        from.Lake != to.Lake,
		PlatformChanged:    from.Platform != to.Platform,
		CounterChanged:     fromCounter != toCounter,
		FromCounter:        fromCounter,
		ToCounter:          toCounter,
		HeaderDiffs:        hDiffs,
		RetireAdded:        setDiff(to.Retire, from.Retire),
		RetireRemoved:      setDiff(from.Retire, to.Retire),
		UnavailableAdded:   setDiff(to.Unavailable, from.Unavailable),
		UnavailableRemoved: setDiff(from.Unavailable, to.Unavailable),
	}
}

func normalizeCounterModel(c string) string {
	if strings.TrimSpace(c) == "" {
		return "sticky"
	}
	return c
}

// DiscoverLocalCandidates lists already-installed Lean 4 toolchains under
// elanHome/toolchains that do not have an embedded profile in repoRoot.
// It never invokes elan or accesses the network.
func DiscoverLocalCandidates(elanHome, repoRoot string) []string {
	if elanHome == "" {
		return nil
	}
	entries, err := os.ReadDir(filepath.Join(elanHome, "toolchains"))
	if err != nil {
		return nil
	}
	const prefix = "leanprover--lean4---"
	var out []string
	for _, e := range entries {
		if !e.IsDir() {
			continue
		}
		label, ok := strings.CutPrefix(e.Name(), prefix)
		if !ok || !IsExactRelease(label) {
			continue
		}
		if hasEmbeddedNativeProfile(repoRoot, label, runtime.GOOS, runtime.GOARCH) || hasEmbeddedSubprocessProfile(repoRoot, label) {
			continue
		}
		out = append(out, label)
	}
	slices.Sort(out)
	return out
}

func elanHomeDir() (string, error) {
	if home := os.Getenv("ELAN_HOME"); home != "" {
		return home, nil
	}
	dir, err := os.UserHomeDir()
	if err != nil {
		return "", err
	}
	return filepath.Join(dir, ".elan"), nil
}

func elanToolchainDir(label string) (string, error) {
	home, err := elanHomeDir()
	if err != nil {
		return "", err
	}
	return filepath.Abs(filepath.Join(home, "toolchains", "leanprover--lean4---"+label))
}

func embeddedProfileFilename(label, goos, goarch string) string {
	if goos == "darwin" && goarch == "arm64" {
		return label + ".json"
	}
	return label + "-" + goos + "-" + goarch + ".json"
}

func hasEmbeddedNativeProfile(repoRoot, label, goos, goarch string) bool {
	p := filepath.Join(repoRoot, "toolchain", "releases", embeddedProfileFilename(label, goos, goarch))
	_, err := os.Stat(p)
	return err == nil
}

func hasEmbeddedSubprocessProfile(repoRoot, label string) bool {
	p := filepath.Join(repoRoot, "toolchain", "releases", label+"-subprocess.json")
	_, err := os.Stat(p)
	return err == nil
}

func runProfilePhase(ctx context.Context, repoRoot string, opts Options) (PhaseReport, *ProfileComparison, *toolchain.Toolchain, *toolchain.Toolchain, []Check, []string) {
	phase := PhaseReport{
		ID:   "prerequisites_profiles",
		Name: "Prerequisites & Toolchain Profiles",
	}
	comp := &ProfileComparison{}
	var prereqs []Check
	var limitations []string

	fromSide, fromTC, fromResCheck, fromRTCheck := resolveToolchainSide(ctx, repoRoot, "from", opts.From, opts.FromProfilePath)
	toSide, toTC, toResCheck, toRTCheck := resolveToolchainSide(ctx, repoRoot, "to", opts.To, opts.ToProfilePath)

	comp.From = fromSide
	comp.To = toSide

	prereqs = append(prereqs, fromResCheck, toResCheck)
	phase.Checks = append(phase.Checks, fromResCheck, toResCheck)
	if fromRTCheck.Name != "" {
		phase.Checks = append(phase.Checks, fromRTCheck)
	}
	if toRTCheck.Name != "" {
		phase.Checks = append(phase.Checks, toRTCheck)
	}

	if fromSide.Origin == OriginCandidateUnembedded {
		limitations = append(limitations, fmt.Sprintf("%s is an unembedded local candidate (not yet approved in toolchain/releases)", fromSide.Label))
	}
	if toSide.Origin == OriginCandidateUnembedded {
		limitations = append(limitations, fmt.Sprintf("%s is an unembedded local candidate (not yet approved in toolchain/releases)", toSide.Label))
	}
	if fromSide.Origin == OriginEmbeddedSubprocess {
		limitations = append(limitations, fmt.Sprintf("%s is embedded as subprocess-only; native binding regeneration and runtime checks are not applicable", fromSide.Label))
	}
	if toSide.Origin == OriginEmbeddedSubprocess {
		limitations = append(limitations, fmt.Sprintf("%s is embedded as subprocess-only; native binding regeneration and runtime checks are not applicable", toSide.Label))
	}

	if fromTC != nil && toTC != nil {
		diff := DiffProfiles(fromTC.Profile, toTC.Profile)
		comp.Diff = &diff
		var details []string
		if diff.RevisionChanged {
			details = append(details, fmt.Sprintf("revision: %s -> %s", fromTC.Profile.Revision, toTC.Profile.Revision))
		}
		if diff.LakeChanged {
			details = append(details, fmt.Sprintf("lake: %s -> %s", fromTC.Profile.Lake, toTC.Profile.Lake))
		}
		if diff.PlatformChanged {
			details = append(details, fmt.Sprintf("platform: %s -> %s", fromTC.Profile.Platform, toTC.Profile.Platform))
		}
		if diff.CounterChanged {
			details = append(details, fmt.Sprintf("counter model changed: %s -> %s (requires separate implementation and counter-boundary tests)", diff.FromCounter, diff.ToCounter))
		}
		changedHeaders := 0
		for _, h := range diff.HeaderDiffs {
			if h.Changed {
				changedHeaders++
				details = append(details, fmt.Sprintf("header %s changed (%s -> %s)", h.Header, shortSHA(h.FromSHA256), shortSHA(h.ToSHA256)))
			}
		}
		if len(diff.RetireAdded) > 0 {
			details = append(details, "retire added: "+strings.Join(diff.RetireAdded, ", "))
		}
		if len(diff.RetireRemoved) > 0 {
			details = append(details, "retire removed: "+strings.Join(diff.RetireRemoved, ", "))
		}
		if len(diff.UnavailableAdded) > 0 {
			details = append(details, "unavailable added: "+strings.Join(diff.UnavailableAdded, ", "))
		}
		if len(diff.UnavailableRemoved) > 0 {
			details = append(details, "unavailable removed: "+strings.Join(diff.UnavailableRemoved, ", "))
		}

		status := StatusPassed
		summary := fmt.Sprintf("profiles identical (%s)", opts.From)
		if diff.HasAnyChange() {
			status = StatusExpectedChange
			summary = fmt.Sprintf("cross-release profile delta (%s -> %s): %d/%d headers changed, counter=%s->%s",
				opts.From, opts.To, changedHeaders, len(diff.HeaderDiffs), diff.FromCounter, diff.ToCounter)
		}
		phase.Checks = append(phase.Checks, Check{
			Name:    "profile_diff",
			Status:  status,
			Summary: summary,
			Details: details,
		})
	} else {
		phase.Checks = append(phase.Checks, Check{
			Name:    "profile_diff",
			Status:  StatusMissingPrerequisite,
			Summary: "skipped profile diff because one or both local toolchains are unavailable",
		})
	}

	if opts.IncludeCandidate {
		if home, err := elanHomeDir(); err == nil {
			comp.LocalCandidates = DiscoverLocalCandidates(home, repoRoot)
			if len(comp.LocalCandidates) > 0 {
				phase.Notes = append(phase.Notes, "installed unembedded local candidates: "+strings.Join(comp.LocalCandidates, ", "))
			}
		}
	}

	phase.Status = RollupStatus(phase.Checks)
	phase.Summary = fmt.Sprintf("from=%s (%s) -> to=%s (%s)", fromSide.Label, fromSide.Origin, toSide.Label, toSide.Origin)
	return phase, comp, fromTC, toTC, prereqs, limitations
}

func resolveToolchainSide(ctx context.Context, repoRoot, role, label, profilePath string) (ToolchainSide, *toolchain.Toolchain, Check, Check) {
	side := ToolchainSide{
		Label:       label,
		ProfilePath: profilePath,
		Origin:      OriginMissing,
	}
	checkName := role + "_toolchain"
	rtCheckName := role + "_runtime"

	// Never run elan; verify installation directory exists on disk first.
	expectedRoot, err := elanToolchainDir(label)
	if err != nil {
		side.Error = err.Error()
		return side, nil, Check{
			Name:    checkName,
			Status:  StatusMissingPrerequisite,
			Summary: fmt.Sprintf("%s toolchain %s: cannot resolve ELAN_HOME: %v", role, label, err),
		}, Check{}
	}
	if info, statErr := os.Stat(expectedRoot); statErr != nil || !info.IsDir() {
		side.Root = expectedRoot
		side.Error = fmt.Sprintf("toolchain %s is not installed at %s", label, expectedRoot)
		return side, nil, Check{
			Name:    checkName,
			Status:  StatusMissingPrerequisite,
			Summary: fmt.Sprintf("%s toolchain %s is not installed locally (rehearse never fetches toolchains)", role, label),
			Details: []string{"expected directory: " + expectedRoot},
		}, Check{}
	}

	var tc toolchain.Toolchain
	if profilePath != "" {
		want, err := LoadCandidateProfile(profilePath)
		if err != nil {
			side.Error = err.Error()
			return side, nil, Check{
				Name:    checkName,
				Status:  StatusFailed,
				Summary: fmt.Sprintf("%s candidate profile %s invalid: %v", role, profilePath, err),
			}, Check{}
		}
		if want.Release != label {
			side.Error = fmt.Sprintf("profile %s targets %s, not %s", profilePath, want.Release, label)
			return side, nil, Check{
				Name:    checkName,
				Status:  StatusFailed,
				Summary: fmt.Sprintf("%s profile release mismatch: %s", role, side.Error),
			}, Check{}
		}
		inspected, err := toolchain.Inspect(ctx, label)
		if err != nil {
			side.Error = err.Error()
			return side, nil, Check{
				Name:    checkName,
				Status:  StatusFailed,
				Summary: fmt.Sprintf("%s toolchain %s inspection failed: %v", role, label, err),
			}, Check{}
		}
		inspected.Profile.Retire = want.Retire
		inspected.Profile.Unavailable = want.Unavailable
		if !reflect.DeepEqual(inspected.Profile, want) {
			side.Error = fmt.Sprintf("candidate profile %s disagrees with installed %s", profilePath, label)
			return side, nil, Check{
				Name:    checkName,
				Status:  StatusFailed,
				Summary: fmt.Sprintf("%s candidate profile disagrees with local installation %s", role, label),
			}, Check{}
		}
		tc = inspected
		side.Origin = OriginExplicitProfile
		side.NativeCapable = len(tc.Profile.Headers) > 0
	} else {
		opened, openErr := toolchain.Open(ctx, label)
		if openErr == nil {
			tc = opened
			side.Origin = OriginEmbedded
			side.NativeCapable = true
		} else if hasEmbeddedNativeProfile(repoRoot, label, runtime.GOOS, runtime.GOARCH) {
			// Embedded native profile exists, so Open failed because the local
			// installation disagrees with the reviewed embedded profile.
			side.Root = expectedRoot
			side.Error = openErr.Error()
			return side, nil, Check{
				Name:    checkName,
				Status:  StatusFailed,
				Summary: fmt.Sprintf("%s toolchain %s disagrees with embedded profile: %v", role, label, openErr),
			}, Check{}
		} else {
			inspected, inspErr := toolchain.Inspect(ctx, label)
			if inspErr != nil {
				side.Root = expectedRoot
				side.Error = inspErr.Error()
				return side, nil, Check{
					Name:    checkName,
					Status:  StatusFailed,
					Summary: fmt.Sprintf("%s toolchain %s inspection failed: %v", role, label, inspErr),
				}, Check{}
			}
			tc = inspected
			if hasEmbeddedSubprocessProfile(repoRoot, label) {
				side.Origin = OriginEmbeddedSubprocess
				side.NativeCapable = false
			} else {
				side.Origin = OriginCandidateUnembedded
				side.NativeCapable = len(tc.Profile.Headers) > 0
			}
		}
	}

	side.Root = tc.Root
	side.Installed = true
	side.Profile = tc.Profile
	side.RuntimePath = tc.RuntimePath()

	resStatus := StatusPassed
	if side.Origin == OriginCandidateUnembedded || side.Origin == OriginExplicitProfile {
		resStatus = StatusExpectedChange
	}
	resCheck := Check{
		Name:   checkName,
		Status: resStatus,
		Summary: fmt.Sprintf("%s toolchain %s resolved (%s, rev=%s, platform=%s)",
			role, label, side.Origin, shortSHA(tc.Profile.Revision), tc.Profile.Platform),
	}

	sum, rtErr := tc.CheckRuntime()
	side.RuntimeSHA256 = sum
	var rtCheck Check
	if rtErr == nil {
		side.RuntimeQualified = true
		rtCheck = Check{
			Name:    rtCheckName,
			Status:  StatusPassed,
			Summary: fmt.Sprintf("%s runtime digest qualified (%s)", role, shortSHA(sum)),
		}
	} else if strings.Contains(rtErr.Error(), "unqualified runtime") {
		side.RuntimeQualified = false
		side.RuntimeNote = rtErr.Error()
		rtCheck = Check{
			Name:    rtCheckName,
			Status:  StatusExpectedChange,
			Summary: fmt.Sprintf("%s runtime digest not yet pinned/qualified (%s, observed=%s)", role, label, shortSHA(sum)),
		}
	} else {
		side.RuntimeQualified = false
		side.RuntimeNote = rtErr.Error()
		rtCheck = Check{
			Name:    rtCheckName,
			Status:  StatusFailed,
			Summary: fmt.Sprintf("%s runtime digest check failed: %v", role, rtErr),
		}
	}

	return side, &tc, resCheck, rtCheck
}

func shortSHA(s string) string {
	if len(s) <= 12 {
		return s
	}
	return s[:12]
}
