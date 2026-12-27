# Release notes

## v0.1.1 (proposed)

In v0.1.0, a project's own pretty-printer hooks or initializers could
change the axioms reported by a query, including hiding `sorryAx`.
Queries and sessions now load project modules as data without running
those hooks. Types that use project notation may print differently.
The exact and canonical statement hashes stay the same.

## v0.1.0

The CLI lists declarations, queries dependencies and summarizes multiple
declarations and their axioms with one import. Queries and editor sessions
can use a reviewed Lean revision without native headers, including 4.34.0.

The first experimental release calls Lean 4.37.1 exports from Go without
cgo. The checked-in bindings cover 213 functions. The golean command
checks toolchain pins, describes a built module and generates Go calls
for supported signatures. Bind rejects nullary data exports.

The same Lean 4.37.1 bindings ran on macOS arm64 and in a Linux arm64
VM, including C comparisons and Hello. Both platforms ran the compiler
and environment tests. Environment queries can reuse a compiled helper.
Set `GOLEAN_QUERY_CACHE=off` to run the script. Audit processes abort on
Lean panics. Generated wrappers document the limits of direct calls.

Linux amd64 remains experimental and unqualified. The other release
profiles support toolchain selection and separate regeneration trials.
Changing the selected toolchain cannot switch an initialized runtime.

Run only trusted projects. A library can execute native code in the Go
process. A successful import or binding check establishes no theorem
about an export's behavior.
