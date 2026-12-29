# Experimental verification checks

Run these commands from the GoLean checkout against trusted projects.
Lake builds and Lean module imports can execute project code.

    go run ./exp/cmd/leanvet -root /path/to/project -mod Demo -json
    go run ./exp/cmd/leanvet -fast -strict -root /path/to/project
    go run ./exp/cmd/goleanvet -manifest /path/to/bridge.json -fast -json

Full inspection builds selected modules, checks transitive axioms against
a policy allowing the three core axioms, and reports unsafe and external
dependencies. Use -allow-compiler to allow compiler axioms. Without -mod,
simple lakefile.toml library names and their submodules are discovered.
For other layouts specify -mod. Review uninspected modules. The leanvet
-no-build shortcut checks source timestamps for selected modules only.
It cannot establish freshness of imported dependencies.

Fast preview scans source. It cannot establish the absence of sorryAx.
Full mode treats source matches as hints. The compiled checks examine
weak-head reduction to True and False hypotheses, and use theorem
dependencies within the selected modules to look for unused Checked
witnesses. These are limited checks, not a kernel replay.

A bridge manifest uses paths relative to the JSON file.

    {
      "lean_root": "lean",
      "go_dirs": ["cmd/check"],
      "bridges": [{
        "lean_file": "lean/Bridge.lean",
        "exports": ["check_input"],
        "wire_tags": ["A"],
        "wire_subkinds": ["input"],
        "verdicts": ["UNKNOWN", "FINDING"]
      }],
      "tracked_fields": ["condition"],
      "subsystems": ["Model"]
    }

Contracts compare named exports and optional literal sets by file.
Go checks use local type information and syntax. They look for unused
fields, unchecked step limits, unknown diagnostics, and mismatched
literal protocol values. They cannot follow arbitrary data flow.
Check coverage.limitations for missing imports and unrecognized encoders.
Each -go directory contributes non-test Go files without build filtering.

Exit 2 means setup or inspection failed or a full audit was incomplete.
Both commands accept -exclude-mod for intentional module omissions. Exit 1 means at least one error
or critical finding, or a warning with -strict. Review coverage and
skipped checks even after exit 0.

## Compare declarations

Capture a built module before and after a change. Rebuild before each capture.

    go run ./exp/cmd/leandiff snapshot -o before.json /path/to/project Demo
    go run ./exp/cmd/leandiff snapshot -o after.json /path/to/project Demo
    go run ./exp/cmd/leandiff -strict -json before.json after.json

Use `-strict` to fail on incomplete evidence. Dependencies outside the
captured modules can leave a comparison incomplete even when statement
hashes match. The optional reference tests read `modules-before.jsonl` and
`modules-after.jsonl` from `GOLEAN_TEST_DIFF_REFERENCE`.

See [declaration indexes and verification manifests](../docs/verification.md) for offline lookups and fresh comparisons with reviewed snapshots.

## Find hidden costs

Report updates that copy and reference counts that tasks contend for in
built modules.

    lake build Demo
    go run ./exp/cmd/leanperf /path/to/project Demo

By default leanperf reports in-place updates in loops of values that
something else still refers to, and parameters that tasks take ownership
of but only read. Use `-all` for boxed numbers, loops that call closures,
other parameters that could be borrowed, and code outside loops.

Start with findings that say only a value's size is used later. Reading
the size before the update avoids that copy. Many others are deliberate,
such as keeping an old state to return to after a failure.

Findings are hints from the compiler's IR. Whether an update copies
depends on reference counts at run time, and leanperf does not know how
often code runs. Some copies are intended, such as growing a buffer.
It can miss a copy when the value passes through a deep result, a
closure or a recursive data structure on its way to the update.
Slow data layouts, such as `Array Nat` where bytes would do, are not
reported. Lines are those of the declaration. Exit status 1 means at least
one finding, or a function with too many paths to check, and 2 means the
inspection failed.

## Experimental MCP server

Start the stdio server from the GoLean checkout with an absolute path
to a built project.

    go run ./exp/cmd/golean-mcp -root "$PWD/examples/hello"

Only use trusted clients and projects. Tactics, elaborators and project
code can execute with your permissions. The server owns its protocol
pipes and closes them on cancellation. It waits for the active request
to finish and reports cleanup errors on stderr. Integration tests exercise
the protocol. The performance measurements for proof workers do not
measure the effect of MCP on agent success rates.
