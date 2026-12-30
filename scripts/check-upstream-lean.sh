#!/usr/bin/env bash
# Narrow, read-only upstream Lean 4 release monitor and compatibility dry-run.
#
# Checks GitHub Releases for leanprover/lean4 against the pinned lean-toolchain
# without modifying any repository files, release pins, issues, or PRs.
# By default, evaluates both the latest stable release and the latest RC
# prerelease; pass --release v4.x.y to evaluate a single manual exact pin.
#
# With --inspect, installs each candidate into an isolated temporary ELAN_HOME
# (or reuses an existing installation), runs `golean add` to diff headers and
# counter model against the pinned profile, and runs:
#   - unprofiled releases: GOLEAN_TEST_UNPROFILED=<rel> go test -json
#     -run '^TestCompatibilityUnprofiledToolchain$' . (fails on skip or nonzero)
#   - known/reviewed pins: go run ./cmd/golean qualify -releases <rel> -json
set -euo pipefail

REPO_ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$REPO_ROOT"

INSPECT=0
TARGET_RELEASE=""
JSON_OUT=""
RELEASES_FILE=""

while [[ $# -gt 0 ]]; do
  case "$1" in
    --inspect)
      INSPECT=1
      shift
      ;;
    --release)
      TARGET_RELEASE="${2:?--release requires a tag such as v4.38.0-rc2}"
      shift 2
      ;;
    --json)
      JSON_OUT="${2:?--json requires an output path}"
      shift 2
      ;;
    --releases-file)
      RELEASES_FILE="${2:?--releases-file requires a JSON path}"
      shift 2
      ;;
    -h|--help)
      echo "usage: $0 [--inspect] [--release v4.x.y] [--json path] [--releases-file path]"
      exit 0
      ;;
    *)
      echo "unknown argument: $1" >&2
      exit 2
      ;;
  esac
done

if [[ -n "$TARGET_RELEASE" && ! "$TARGET_RELEASE" =~ ^v4\.[0-9]+\.[0-9]+(-rc[0-9]+)?$ ]]; then
  echo "ERROR: invalid release tag: $TARGET_RELEASE" >&2
  exit 2
fi

PINNED="$(tr -d '[:space:]' < lean-toolchain)"
PINNED="${PINNED#leanprover/lean4:}"

TMP_DIR="$(mktemp -d "${TMPDIR:-/tmp}/golean-upstream-check.XXXXXX")"
trap 'rm -rf "$TMP_DIR"' EXIT

releases_json="$TMP_DIR/releases.json"
if [[ -n "$RELEASES_FILE" ]]; then
  cp "$RELEASES_FILE" "$releases_json"
elif [[ -n "$TARGET_RELEASE" ]]; then
  echo "[]" > "$releases_json"
else
  curl -fsSL -H "Accept: application/vnd.github+json" \
    "https://api.github.com/repos/leanprover/lean4/releases?per_page=100" \
    -o "$releases_json"
fi

python3 - "$releases_json" > "$TMP_DIR/tags" <<'PY'
import json, re, sys
tags = [r["tag_name"] for r in json.load(open(sys.argv[1])) if not r.get("draft")]
for suffix in ("", r"-rc[0-9]+"):
    pattern = re.compile(r"v4\.[0-9]+\.[0-9]+" + suffix)
    print(next((t for t in tags if pattern.fullmatch(t)), ""))
PY
{
  read -r LATEST_STABLE
  read -r LATEST_RC
} < "$TMP_DIR/tags"
if [[ -n "$TARGET_RELEASE" ]]; then
  CANDIDATES=("$TARGET_RELEASE")
elif [[ -n "$LATEST_STABLE" && -n "$LATEST_RC" ]]; then
  CANDIDATES=("$LATEST_STABLE" "$LATEST_RC")
else
  echo "Could not find both a stable release and an RC" >&2
  exit 1
fi

is_reviewed_pin() {
  local rel="$1"
  [[ -f "toolchain/releases/${rel}.json" || -f "toolchain/releases/${rel}-subprocess.json" ]]
}

echo "## Upstream Lean Compatibility Dry-Run"
echo ""
echo "- Pinned release (\`lean-toolchain\`): \`${PINNED}\`"
if [[ -n "$TARGET_RELEASE" ]]; then
  echo "- Mode: manual exact pin (\`${TARGET_RELEASE}\`)"
else
  echo "- Mode: weekly monitor (latest stable + latest RC)"
  echo "- Latest upstream stable: \`${LATEST_STABLE:-none}\`"
  echo "- Latest upstream RC: \`${LATEST_RC:-none}\`"
fi
if [[ ${#CANDIDATES[@]} -gt 0 ]]; then
  echo "- Candidates to evaluate: ${CANDIDATES[*]}"
else
  echo "- Candidates to evaluate: none"
fi
echo "- Repository modified: \`false\` (read-only dry-run)"
echo ""

RESULTS_DIR="$TMP_DIR/results"
mkdir -p "$RESULTS_DIR"

OVERALL_OK=1

if [[ "$INSPECT" -eq 1 && ${#CANDIDATES[@]} -gt 0 ]]; then
  if [[ -d "${ELAN_HOME:-$HOME/.elan}/bin" ]]; then
    export PATH="${ELAN_HOME:-$HOME/.elan}/bin:$PATH"
  fi
  if ! command -v elan >/dev/null 2>&1; then
    echo "ERROR: elan not found on PATH; cannot run --inspect" >&2
    exit 1
  fi

  goos="$(go env GOOS)"
  goarch="$(go env GOARCH)"
  if [[ "$goos" == "darwin" && "$goarch" == "arm64" ]]; then
    pinned_profile="toolchain/releases/${PINNED}.json"
  else
    pinned_profile="toolchain/releases/${PINNED}-${goos}-${goarch}.json"
  fi

  idx=0
  for rel in "${CANDIDATES[@]}"; do
    idx=$((idx + 1))
    mode="unprofiled"
    if is_reviewed_pin "$rel"; then
      mode="reviewed"
    fi

    existing_home="${ELAN_HOME:-$HOME/.elan}"
    if [[ -x "${existing_home}/toolchains/leanprover--lean4---${rel}/bin/lean" ]]; then
      inspect_elan_home="$existing_home"
    else
      inspect_elan_home="$TMP_DIR/elan-${idx}"
      mkdir -p "$inspect_elan_home"
      ELAN_HOME="$inspect_elan_home" elan toolchain install "leanprover/lean4:${rel}" >&2
    fi

    cand_json="$TMP_DIR/candidate-${idx}.json"
    header_diff="skipped"
    if GOWORK=off ELAN_HOME="$inspect_elan_home" go run ./cmd/golean add "$rel" > "$cand_json"; then
      header_diff="$(python3 - "$pinned_profile" "$cand_json" <<'PY'
import json, sys
old = json.load(open(sys.argv[1]))
new = json.load(open(sys.argv[2]))
changes = []
for h in sorted(set(old.get("headers", {})) | set(new.get("headers", {}))):
    oh = old.get("headers", {}).get(h)
    nh = new.get("headers", {}).get(h)
    changes.append(f"{h}: {'changed' if oh != nh else 'unchanged'}")
old_counter = old.get("counter", "sticky")
new_counter = new.get("counter", "sticky")
if old_counter != new_counter:
    changes.append(f"counter: {old_counter} -> {new_counter}")
else:
    changes.append(f"counter: {new_counter} (unchanged)")
print("; ".join(changes))
PY
)"
    else
      unlink "$cand_json"
      OVERALL_OK=0
      header_diff="golean add failed"
    fi

    check_ok="false"
    check_path=""
    check_detail=""

    if [[ "$mode" == "unprofiled" ]]; then
      check_path="TestCompatibilityUnprofiledToolchain"
      test_log="$TMP_DIR/compat-${idx}.json"
      set +e
      GOWORK=off GOLEAN_QUERY_CACHE=off ELAN_HOME="$inspect_elan_home" \
        GOLEAN_TEST_UNPROFILED="$rel" \
        go test -count=1 -timeout 10m -json -run '^TestCompatibilityUnprofiledToolchain$' . \
        > "$test_log" 2>&1
      test_rc=$?
      set -e

      gate_out="$(python3 - "$test_log" "$test_rc" <<'PY'
import json, sys

log_path, rc = sys.argv[1], int(sys.argv[2])
passed = False
skipped = []
failed = []
parse_err = None
try:
    for line in open(log_path):
        line = line.strip()
        if not line.startswith("{"):
            continue
        ev = json.loads(line)
        t = ev.get("Test", "")
        act = ev.get("Action", "")
        if not t:
            continue
        if act == "skip":
            skipped.append(t)
        elif act == "fail":
            failed.append(t)
        elif act == "pass" and t == "TestCompatibilityUnprofiledToolchain":
            passed = True
except Exception as e:
    parse_err = str(e)

if parse_err:
    print(f"FAIL|json parse error: {parse_err}")
elif rc != 0:
    print(f"FAIL|go test exited {rc} (failed={failed} skipped={skipped})")
elif skipped:
    print(f"FAIL|disallowed skip detected: {skipped}")
elif failed or not passed:
    print(f"FAIL|TestCompatibilityUnprofiledToolchain did not pass (failed={failed})")
else:
    print("PASS|TestCompatibilityUnprofiledToolchain passed with 0 skips")
PY
)"
      if [[ "$gate_out" == PASS\|* ]]; then
        check_ok="true"
        check_detail="${gate_out#PASS|}"
      else
        check_ok="false"
        check_detail="${gate_out#FAIL|}"
        OVERALL_OK=0
        tail -30 "$test_log" >&2
      fi
    else
      check_path="golean qualify"
      qualify_log="$TMP_DIR/qualify-${idx}.json"
      set +e
      GOWORK=off GOLEAN_QUERY_CACHE=off ELAN_HOME="$inspect_elan_home" \
        go run ./cmd/golean qualify -releases "$rel" -json \
        > "$qualify_log" 2>&1
      qualify_rc=$?
      set -e

      gate_out="$(python3 - "$qualify_log" "$qualify_rc" "$rel" <<'PY'
import json, sys

log_path, rc, want_rel = sys.argv[1], int(sys.argv[2]), sys.argv[3]
if rc != 0:
    print(f"FAIL|golean qualify exited {rc}")
    sys.exit(0)
try:
    rep = json.load(open(log_path))
except Exception as e:
    print(f"FAIL|invalid qualify JSON: {e}")
    sys.exit(0)
rels = [r for r in rep.get("releases", []) if r.get("release") == want_rel]
if rep.get("passed") is True and len(rels) == 1 and rels[0].get("subprocess_passed") is True:
    print(f"PASS|golean qualify passed for reviewed pin {want_rel}")
else:
    print(f"FAIL|golean qualify did not pass for {want_rel}")
PY
)"
      if [[ "$gate_out" == PASS\|* ]]; then
        check_ok="true"
        check_detail="${gate_out#PASS|}"
      else
        check_ok="false"
        check_detail="${gate_out#FAIL|}"
        OVERALL_OK=0
      fi
    fi

    echo "### Candidate \`${rel}\` (${mode})"
    echo ""
    echo "- Verification path: \`${check_path}\`"
    echo "- Passed: \`${check_ok}\` (${check_detail})"
    echo "- Header/counter comparison vs \`${PINNED}\`: ${header_diff}"
    if [[ "$mode" == "unprofiled" ]]; then
      echo "- Next manual step (if adopting): \`golean preview candidate.json \$LIBGEN\`"
    fi
    echo ""

    python3 - "$RESULTS_DIR/${idx}.json" "$rel" "$mode" "$check_path" "$check_ok" "$check_detail" "$header_diff" "$cand_json" <<'PY'
import json, os, sys
out, rel, mode, path, ok, detail, hdiff, cpath = sys.argv[1:]
entry = {
    "release": rel,
    "classification": mode,
    "verification_path": path,
    "passed": ok == "true",
    "detail": detail,
    "header_diff": hdiff,
}
if os.path.exists(cpath):
    entry["candidate_profile"] = json.load(open(cpath))
with open(out, "w") as f:
    json.dump(entry, f, indent=2)
PY
  done
fi

if [[ -n "$JSON_OUT" ]]; then
  python3 - "$JSON_OUT" "$PINNED" "$LATEST_STABLE" "$LATEST_RC" "$TARGET_RELEASE" "$OVERALL_OK" "$RESULTS_DIR" <<'PY'
import glob, json, sys
out, pinned, stable, rc, manual, overall_ok, rdir = sys.argv[1:]
results = []
for p in sorted(glob.glob(f"{rdir}/*.json")):
    results.append(json.load(open(p)))
rep = {
    "pinned": pinned,
    "latest_stable": stable,
    "latest_rc": rc,
    "manual_release": manual,
    "passed": overall_ok == "1" if results else None,
    "repo_modified": False,
    "results": results,
}
with open(out, "w") as f:
    json.dump(rep, f, indent=2)
    f.write("\n")
PY
fi

if [[ "$OVERALL_OK" -ne 1 ]]; then
  exit 1
fi
