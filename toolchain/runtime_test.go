package toolchain

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"os"
	"strings"
	"testing"

	"github.com/tmc/golean/liblean"
)

func TestIncompatibleRuntime(t *testing.T) {
	for _, release := range []string{"v4.37.1", "v4.36.0", "v4.29.1"} {
		if checkRuntime(Profile{Release: release, Platform: "darwin-arm64"}, "incorrect") == nil {
			t.Fatal("accepted incompatible library")
		}
	}
}

func TestRuntimeProfiles(t *testing.T) {
	for _, platform := range []string{"darwin-arm64", "linux-arm64", "linux-amd64"} {
		goos, arch, _ := strings.Cut(platform, "-")
		path := profilePath("v4.36.0", goos, arch)
		b, err := profiles.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		var p Profile
		if err := json.Unmarshal(b, &p); err != nil {
			t.Fatal(err)
		}
		if p.Platform != platform || p.Release != "v4.36.0" {
			t.Fatalf("%s: wrong release or platform", path)
		}
		digest, err := runtimes.ReadFile("runtime-" + p.Release + "-" + platform + ".sha256")
		if err != nil {
			t.Fatal(err)
		}
		sum, err := hex.DecodeString(strings.TrimSpace(string(digest)))
		if err != nil || len(sum) != sha256.Size {
			t.Fatalf("%s: invalid digest", platform)
		}
	}
}

func TestNativePin(t *testing.T) {
	pin, err := os.ReadFile("../lean-toolchain")
	if err != nil {
		t.Fatal(err)
	}
	release := strings.TrimPrefix(strings.TrimSpace(string(pin)), "leanprover/lean4:")
	if release != liblean.HeaderRelease {
		t.Fatalf("pin %s differs from generated %s", release, liblean.HeaderRelease)
	}
	digests := map[string]string{}
	for _, platform := range []string{"darwin-arm64", "linux-arm64", "linux-amd64"} {
		goos, arch, _ := strings.Cut(platform, "-")
		data, err := profiles.ReadFile(profilePath(release, goos, arch))
		if err != nil {
			t.Fatal(err)
		}
		var p Profile
		if err := json.Unmarshal(data, &p); err != nil {
			t.Fatal(err)
		}
		if p.Platform != platform || p.Release != release || p.Revision != liblean.HeaderCommit || p.Headers["lean/lean.h"] != liblean.HeaderSHA256 {
			t.Fatalf("generated provenance differs from %s %s profile", release, platform)
		}
		b, err := runtimes.ReadFile("runtime-" + release + "-" + platform + ".sha256")
		if err != nil {
			t.Fatal(err)
		}
		digest := strings.TrimSpace(string(b))
		if sum, err := hex.DecodeString(digest); err != nil || len(sum) != sha256.Size {
			t.Fatalf("invalid %s %s digest", release, platform)
		}
		digests[platform] = digest
	}
	for platform := range digests {
		for source, sum := range digests {
			err := checkRuntime(Profile{Release: release, Platform: platform}, sum)
			if (err == nil) != (platform == source) {
				t.Errorf("%s runtime on %s: %v", source, platform, err)
			}
		}
	}
}
