package toolchain

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"slices"
)

// Identity summarizes a verified Lean toolchain installation for receipts
// and content-addressed cache keys.
type Identity struct {
	Release  string `json:"release"`
	Revision string `json:"revision"`
	Platform string `json:"platform"`
	Lake     string `json:"lake"`
	Digest   string `json:"digest"`
}

// Identity returns a deterministic fingerprint of t's verified profile.
func (t Toolchain) Identity() Identity {
	return t.Profile.Identity()
}

// Identity returns a deterministic fingerprint of p.
func (p Profile) Identity() Identity {
	h := sha256.New()
	writeField := func(k, v string) {
		fmt.Fprintf(h, "%s:%d:%s\n", k, len(v), v)
	}
	writeField("release", p.Release)
	writeField("revision", p.Revision)
	writeField("platform", p.Platform)
	writeField("lake", p.Lake)
	if len(p.Headers) > 0 {
		keys := make([]string, 0, len(p.Headers))
		for k := range p.Headers {
			keys = append(keys, k)
		}
		slices.Sort(keys)
		for _, k := range keys {
			writeField("header:"+k, p.Headers[k])
		}
	}
	return Identity{
		Release:  p.Release,
		Revision: p.Revision,
		Platform: p.Platform,
		Lake:     p.Lake,
		Digest:   hex.EncodeToString(h.Sum(nil)),
	}
}
