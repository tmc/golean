# Release notes

## v0.1.0 (proposed)

The CLI lists declarations, queries dependencies and summarizes multiple
declarations and their axioms with one import. Queries and editor sessions
can use a reviewed Lean revision without native headers, including 4.34.0.

The first experimental release calls Lean 4.37.1 exports from Go without
cgo. The checked-in bindings cover 213 functions. The golean command
checks toolchain pins, describes a built module and generates Go calls
for supported signatures. Bind rejects nullary data exports.

The current native target is macOS arm64. The Linux arm64 VM run used Lean 4.36.0.
Linux amd64 remains experimental and unqualified. The other release
profiles support toolchain selection and separate regeneration trials.
Changing the selected toolchain cannot switch an initialized runtime.

Run only trusted projects. A library can execute native code in the Go
process. A successful import or binding check establishes no theorem
about an export's behavior.
