#!/usr/bin/env bash
# Native Linux amd64 qualification gate for GoLean + Lean v4.37.1.
#
# Refuses to run on non-Linux or non-x86_64 hosts (cross-compilation and
# emulation do not count as native qualification). Verifies the exact pinned
# Lean v4.37.1 profile, runtime library digest, real native symbols, inline C
# comparisons, callbacks, generated rich/isolated bindings, external consumer,
# and Hello example with strict non-skip JSON event gates.
set -euo pipefail

RELEASE="v4.37.1"
EXPECTED_REVISION="6be762c4573d467cf3159beda61a8e74cc269a36"
EXPECTED_ARCHIVE_SHA256="dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1"
EXPECTED_RUNTIME_SHA256="56ded81cf7e8314eaa45126b793749b574a7dfe82f780b5412704a53faebce5e"

os_name="$(uname -s)"
arch_name="$(uname -m)"
if [[ "$os_name" != "Linux" || "$arch_name" != "x86_64" ]]; then
  echo "ERROR: qualify-linux-amd64.sh requires a native Linux x86_64 host (got ${os_name}/${arch_name})." >&2
  echo "Cross-compilation and emulation do not count as native qualification." >&2
  exit 1
fi

# Reject QEMU user-mode emulation if detected via /proc/cpuinfo or binfmt.
if [[ -r /proc/self/exe ]] && grep -qi 'qemu' /proc/cpuinfo 2>/dev/null; then
  echo "ERROR: QEMU emulation detected in /proc/cpuinfo; native x86_64 hardware required." >&2
  exit 1
fi

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

export GOWORK=off
export CGO_ENABLED=0
export GOLEAN_TEST_RELEASE="$RELEASE"
export GOLEAN_TEST_HELLO=1
export GOLEAN_TEST_RICH=1
export GOLEAN_TEST_NATIVE=1
export GOLEAN_QUERY_CACHE=off
if [[ -d "${ELAN_HOME:-$HOME/.elan}/bin" ]]; then
  export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
fi

# Optional: verify downloaded upstream archive digest if ARCHIVE_PATH is provided.
if [[ -n "${LEAN_ARCHIVE_PATH:-}" ]]; then
  echo "==> Verifying upstream archive digest ($EXPECTED_ARCHIVE_SHA256)"
  echo "${EXPECTED_ARCHIVE_SHA256}  ${LEAN_ARCHIVE_PATH}" | sha256sum -c -
fi

echo "==> Host provenance"
uname -a
go version
cc --version | head -n 1

echo "==> Checking pinned Lean $RELEASE profile and revision"
check_out="$(go run ./cmd/golean check "$RELEASE")"
echo "$check_out"
if [[ "$check_out" != "$RELEASE $EXPECTED_REVISION" ]]; then
  echo "ERROR: expected '$RELEASE $EXPECTED_REVISION', got '$check_out'" >&2
  exit 1
fi

echo "==> Verifying libleanshared.so runtime digest"
libdir="$(go run ./cmd/golean exec "$RELEASE" lean --print-libdir)"
libpath="${libdir}/libleanshared.so"
echo "${EXPECTED_RUNTIME_SHA256}  ${libpath}" | sha256sum -c -

TMP_LOG_DIR="$(mktemp -d "${TMPDIR:-/tmp}/golean-linux-amd64-qualify.XXXXXX")"
trap 'rm -rf "$TMP_LOG_DIR"' EXIT

echo "==> Running golean qualify -releases $RELEASE -native -json"
qualify_json="$TMP_LOG_DIR/qualify.json"
go run ./cmd/golean qualify -releases "$RELEASE" -native -json | tee "$qualify_json"
python3 - "$qualify_json" "$RELEASE" "$EXPECTED_RUNTIME_SHA256" <<'PY'
import json, sys
rep = json.load(open(sys.argv[1]))
want_rel, want_sha = sys.argv[2], sys.argv[3]
assert rep.get("passed") is True, f"qualify passed != true: {rep}"
assert rep.get("platform") == "linux-amd64", f"platform != linux-amd64: {rep.get('platform')}"
rels = [r for r in rep.get("releases", []) if r.get("release") == want_rel]
assert len(rels) == 1, f"missing release {want_rel}"
r = rels[0]
assert r.get("subprocess_passed") is True, f"subprocess_passed != true: {r}"
assert r.get("profile_checked") is True, f"profile_checked != true: {r}"
assert r.get("runtime_checked") is True, f"runtime_checked != true: {r}"
assert r.get("runtime_sha256") == want_sha, f"runtime_sha256 mismatch: {r.get('runtime_sha256')}"
assert r.get("native_executed") is True, f"native_executed != true: {r}"
assert r.get("native_passed") is True, f"native_passed != true: {r}"
for dc in r.get("differential_checks", []):
    if not dc.get("skipped"):
        assert dc.get("passed") is True, f"differential check failed: {dc}"
print("qualify JSON gate: OK")
PY

echo "==> Running native symbols, inline C comparisons, callbacks, rich/isolated bindings, consumer, and Hello"
test_json="$TMP_LOG_DIR/native-tests.json"
go test -p 1 -count=1 -timeout 25m -json \
  -run '^(TestSymbols|TestInline|TestVersion|TestPlatformTarget|TestLayout|TestScalars|TestString|TestOwnedArgument|TestNat|TestConstructor|TestIOResult|TestCallbacks|TestIntegrationConsumerLive|TestRichNative|TestIsolatedCyclicInductive|TestHello|TestNativeExample|TestCallbacksExample)$' \
  ./liblean . ./internal/bind ./examples/hello ./examples/native ./examples/callbacks \
  > "$test_json" || {
    # The temporary log is removed at exit. Keep test diagnostics in CI.
    python3 - "$test_json" <<'PY'
import json, sys
for line in open(sys.argv[1]):
    event = json.loads(line)
    if event.get("Action") == "output" and not event.get("Output", "").startswith(("=== RUN", "--- PASS")):
        print(event["Output"], end="", file=sys.stderr)
PY
    exit 1
  }

python3 - "$test_json" "liblean/surface.json" <<'PY'
import json, sys

test_json, surface_path = sys.argv[1], sys.argv[2]
surface = json.load(open(surface_path))
inline_tested = surface["inline"]["tested"]
assert len(inline_tested) > 0, "surface.json has no tested inline cases"

required = {
    "github.com/tmc/golean/liblean": ["TestSymbols", "TestInline"] + [f"TestInline/{n}" for n in inline_tested],
    "github.com/tmc/golean": [
        "TestVersion",
        "TestPlatformTarget",
        "TestLayout",
        "TestScalars",
        "TestString",
        "TestOwnedArgument",
        "TestNat",
        "TestConstructor",
        "TestIOResult",
        "TestCallbacks",
        "TestIntegrationConsumerLive",
    ],
    "github.com/tmc/golean/internal/bind": [
        "TestRichNative",
        "TestIsolatedCyclicInductive",
    ],
    "github.com/tmc/golean/examples/hello": ["TestHello"],
    "github.com/tmc/golean/examples/native": ["TestNativeExample"],
    "github.com/tmc/golean/examples/callbacks": ["TestCallbacksExample"],
}

passed = set()
skipped = set()
failed = set()
for line in open(test_json):
    ev = json.loads(line)
    pkg = ev.get("Package", "")
    test = ev.get("Test", "")
    act = ev.get("Action", "")
    if not test:
        continue
    key = (pkg, test)
    if act == "pass":
        passed.add(key)
    elif act == "skip":
        skipped.add(key)
    elif act == "fail":
        failed.add(key)

errors = []
total_req = 0
for pkg, tests in required.items():
    for t in tests:
        total_req += 1
        key = (pkg, t)
        if key in failed:
            errors.append(f"FAILED: {pkg}.{t}")
        elif key in skipped:
            errors.append(f"SKIPPED (disallowed): {pkg}.{t}")
        elif key not in passed:
            errors.append(f"MISSING PASS: {pkg}.{t}")

if errors:
    print("Native Linux amd64 non-skip gate FAILED:", file=sys.stderr)
    for e in errors[:50]:
        print("  " + e, file=sys.stderr)
    if len(errors) > 50:
        print(f"  ... and {len(errors) - 50} more", file=sys.stderr)
    sys.exit(1)

print(f"Native Linux amd64 non-skip gate PASSED: {total_req} required tests/subtests passed, 0 skipped, 0 failed.")
PY
