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
	data, err := profiles.ReadFile("releases/" + release + ".json")
	if err != nil {
		t.Fatal(err)
	}
	var p Profile
	if err := json.Unmarshal(data, &p); err != nil {
		t.Fatal(err)
	}
	if p.Revision != liblean.HeaderCommit || p.Headers["lean/lean.h"] != liblean.HeaderSHA256 {
		t.Fatalf("generated provenance differs from %s profile", release)
	}
	b, err := runtimes.ReadFile("runtime-" + release + "-" + p.Platform + ".sha256")
	if err != nil {
		t.Fatal(err)
	}
	if sum, err := hex.DecodeString(strings.TrimSpace(string(b))); err != nil || len(sum) != sha256.Size {
		t.Fatalf("invalid %s digest", release)
	}
	if checkRuntime(Profile{Release: release, Platform: "linux-amd64"}, strings.TrimSpace(string(b))) == nil && p.Platform != "linux-amd64" {
		t.Fatal("accepted runtime for another platform")
	}
}
