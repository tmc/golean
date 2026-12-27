package toolchain

import "testing"

func TestIdentityDeterministic(t *testing.T) {
	p1 := Profile{
		Release:  "v4.29.1",
		Revision: "f72c35b3f637c8c6571d353742168ab66cc22c00",
		Platform: "darwin-arm64",
		Lake:     "Lake version 5.0.0-src+f72c35b (Lean version 4.29.1)",
		Headers: map[string]string{
			"lean/lean.h":   "aaa",
			"lean/config.h": "bbb",
		},
	}
	p2 := Profile{
		Release:  p1.Release,
		Revision: p1.Revision,
		Platform: p1.Platform,
		Lake:     p1.Lake,
		Headers: map[string]string{
			"lean/config.h": "bbb",
			"lean/lean.h":   "aaa",
		},
	}
	id1 := p1.Identity()
	id2 := (Toolchain{Profile: p2}).Identity()
	if id1 != id2 {
		t.Fatalf("identities differ: %+v vs %+v", id1, id2)
	}
	if len(id1.Digest) != 64 {
		t.Fatalf("unexpected digest length %d: %q", len(id1.Digest), id1.Digest)
	}

	p3 := p1
	p3.Revision = "0000000000000000000000000000000000000000"
	if p3.Identity().Digest == id1.Digest {
		t.Fatal("different revisions produced identical digest")
	}
}
