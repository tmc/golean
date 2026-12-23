// Package worker runs one bounded subprocess per batch. A batch ends at
// EOF. Only a successful exit with bounded output can return a result.
// Callers must validate the reply, including any modeled errors. A process
// boundary does not sandbox project code or detect silent default values.
package worker
