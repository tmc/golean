package liblean

// The shared bindings are generated with macOS headers. Of the literals
// emitted by gen-lean, only LEAN_PLATFORM_TARGET differs on Linux amd64.
// TestPlatformTarget checks the public operation against the active header.
func init() {
	ixStr2 = []byte("x86_64-unknown-linux-gnu\x00")
}
