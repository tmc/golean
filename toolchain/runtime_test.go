package toolchain

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"strings"
	"testing"
)

func TestIncompatibleRuntime(t *testing.T) {
	for _, release := range []string{"v4.36.0", "v4.29.1"} {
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
