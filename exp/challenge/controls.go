package challenge

import (
	"context"
	"errors"
	"fmt"
	"maps"
	"math"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/tmc/golean/exp/internal/axioms"
)

// FiniteFunc represents a total function from {0, ..., DomainSize-1} to
// {0, ..., CodomainSize-1}.
type FiniteFunc struct {
	DomainSize   int   `json:"domain_size"`
	CodomainSize int   `json:"codomain_size"`
	Map          []int `json:"map"`
}

// Validate checks that f defines a well-formed total finite function.
func (f FiniteFunc) Validate() error {
	if f.DomainSize < 0 {
		return fmt.Errorf("negative domain size %d", f.DomainSize)
	}
	if f.CodomainSize < 0 {
		return fmt.Errorf("negative codomain size %d", f.CodomainSize)
	}
	if len(f.Map) != f.DomainSize {
		return fmt.Errorf("map length %d does not match domain size %d", len(f.Map), f.DomainSize)
	}
	for x, y := range f.Map {
		if y < 0 || y >= f.CodomainSize {
			return fmt.Errorf("map[%d] = %d out of codomain [0,%d)", x, y, f.CodomainSize)
		}
	}
	return nil
}

// IsInjective reports whether f is valid and maps distinct domain elements to
// distinct codomain elements.
func (f FiniteFunc) IsInjective() bool {
	if err := f.Validate(); err != nil {
		return false
	}
	seen := make([]bool, f.CodomainSize)
	for _, y := range f.Map {
		if seen[y] {
			return false
		}
		seen[y] = true
	}
	return true
}

// IsSurjective reports whether f is valid and hits every element of its
// codomain.
func (f FiniteFunc) IsSurjective() bool {
	if err := f.Validate(); err != nil {
		return false
	}
	seen := make([]bool, f.CodomainSize)
	distinct := 0
	for _, y := range f.Map {
		if !seen[y] {
			seen[y] = true
			distinct++
		}
	}
	return distinct == f.CodomainSize
}

// Compose returns the function composition f ∘ g where g : A -> B and f : B -> C.
func Compose(f, g FiniteFunc) (FiniteFunc, error) {
	if err := g.Validate(); err != nil {
		return FiniteFunc{}, fmt.Errorf("invalid g: %w", err)
	}
	if err := f.Validate(); err != nil {
		return FiniteFunc{}, fmt.Errorf("invalid f: %w", err)
	}
	if g.CodomainSize != f.DomainSize {
		return FiniteFunc{}, fmt.Errorf("compose domain mismatch: g codomain %d != f domain %d", g.CodomainSize, f.DomainSize)
	}
	out := make([]int, g.DomainSize)
	for x, mid := range g.Map {
		out[x] = f.Map[mid]
	}
	return FiniteFunc{
		DomainSize:   g.DomainSize,
		CodomainSize: f.CodomainSize,
		Map:          out,
	}, nil
}

// CheckLeftCancel checks the left-cancellation law on a single pair of finite
// functions g : A -> B and f : B -> C.
//
// When requireSurjectiveG is false, it tests the invalid missing-premise law
// Injective(f ∘ g) -> Injective(f). When requireSurjectiveG is true, it tests
// the valid law Injective(f ∘ g) ∧ Surjective(g) -> Injective(f).
func CheckLeftCancel(f, g FiniteFunc, requireSurjectiveG bool) Result {
	start := time.Now()
	name := "left_cancel_missing_premise"
	if requireSurjectiveG {
		name = "left_cancel_surjective_g"
	}
	fg, err := Compose(f, g)
	if err != nil {
		return inconclusiveResult(name, FailureEvalError, fmt.Errorf("check left cancel: %w", err), start)
	}
	injFG := fg.IsInjective()
	surjG := g.IsSurjective()
	injF := f.IsInjective()
	premisesHeld := injFG && (!requireSurjectiveG || surjG)
	domain := fmt.Sprintf("A=%d,B=%d,C=%d", g.DomainSize, f.DomainSize, f.CodomainSize)
	inputs := map[string]string{
		"A":        strconv.Itoa(g.DomainSize),
		"B":        strconv.Itoa(f.DomainSize),
		"C":        strconv.Itoa(f.CodomainSize),
		"f":        formatIntSlice(f.Map),
		"g":        formatIntSlice(g.Map),
		"f_comp_g": formatIntSlice(fg.Map),
	}
	bounds := map[string]int{
		"A": g.DomainSize,
		"B": f.DomainSize,
		"C": f.CodomainSize,
	}
	if premisesHeld && !injF {
		return Result{
			Name:         name,
			Status:       StatusRefuted,
			FailureClass: FailureMissingPremise,
			Witness: &Witness{
				Kind:           WitnessCountermodel,
				Domain:         domain,
				Inputs:         inputs,
				PremisesHeld:   true,
				ConclusionHeld: false,
				Expected:       "injective(f) = true",
				Observed:       "injective(f) = false",
				Detail:         fmt.Sprintf("countermodel on %s: f∘g=%s is injective but f=%s is not (surjective(g)=%t)", domain, formatIntSlice(fg.Map), formatIntSlice(f.Map), surjG),
			},
			Bounds:  bounds,
			Elapsed: time.Since(start),
		}
	}
	if premisesHeld {
		return Result{
			Name:   name,
			Status: StatusPassed,
			NonVacuity: &NonVacuityReport{
				SatisfyingCount: 1,
				TotalChecked:    1,
				Accepted:        true,
				Sample:          inputs,
				Reason:          "premises and conclusion held on supplied instance",
			},
			Bounds:  bounds,
			Elapsed: time.Since(start),
		}
	}
	return Result{
		Name:   name,
		Status: StatusPassed,
		NonVacuity: &NonVacuityReport{
			SatisfyingCount: 0,
			TotalChecked:    1,
			Accepted:        false,
			Reason:          "premises did not hold on supplied instance",
		},
		Bounds:  bounds,
		Elapsed: time.Since(start),
	}
}

// SearchLeftCancel exhaustively checks [CheckLeftCancel] across all chains
// g : A -> B, f : B -> C with 1 <= |A|, |B|, |C| <= maxSize.
//
// For maxSize=3 this searches all 1,618 width-2 finite function chains
// (matching ct/exp/lemmas). If ctx is canceled or its deadline expires,
// SearchLeftCancel returns [StatusInconclusive].
func SearchLeftCancel(ctx context.Context, maxSize int, requireSurjectiveG bool) Result {
	start := time.Now()
	if ctx == nil {
		ctx = context.Background()
	}
	name := "left_cancel_missing_premise"
	if requireSurjectiveG {
		name = "left_cancel_surjective_g"
	}
	if maxSize < 1 {
		return inconclusiveResult(name, FailureEvalError, fmt.Errorf("invalid maxSize %d: expected >= 1", maxSize), start)
	}

	totalChecked := 0
	satisfying := 0
	var sample map[string]string
	var cancelled Result
	var refuted *Result

	for a := 1; a <= maxSize && refuted == nil && cancelled.Status == ""; a++ {
		for b := 1; b <= maxSize && refuted == nil && cancelled.Status == ""; b++ {
			for c := 1; c <= maxSize && refuted == nil && cancelled.Status == ""; c++ {
				gMap := make([]int, a)
				fMap := make([]int, b)
				var assignG func(int)
				var assignF func(int)
				assignF = func(i int) {
					if refuted != nil || cancelled.Status != "" {
						return
					}
					if i == b {
						if err := ctx.Err(); err != nil {
							cancelled = contextInconclusive(name, err, start)
							return
						}
						totalChecked++
						f := FiniteFunc{DomainSize: b, CodomainSize: c, Map: slices.Clone(fMap)}
						g := FiniteFunc{DomainSize: a, CodomainSize: b, Map: slices.Clone(gMap)}
						r := CheckLeftCancel(f, g, requireSurjectiveG)
						if r.Status == StatusRefuted {
							r.Bounds = map[string]int{"max_size": maxSize, "checked": totalChecked}
							r.Elapsed = time.Since(start)
							refuted = &r
							return
						}
						if r.NonVacuity != nil && r.NonVacuity.SatisfyingCount > 0 {
							satisfying++
							if sample == nil {
								sample = maps.Clone(r.NonVacuity.Sample)
							}
						}
						return
					}
					for y := 0; y < c; y++ {
						fMap[i] = y
						assignF(i + 1)
					}
				}
				assignG = func(i int) {
					if refuted != nil || cancelled.Status != "" {
						return
					}
					if i == a {
						assignF(0)
						return
					}
					for y := 0; y < b; y++ {
						gMap[i] = y
						assignG(i + 1)
					}
				}
				assignG(0)
			}
		}
	}

	if cancelled.Status != "" {
		return cancelled
	}
	if refuted != nil {
		return *refuted
	}
	if satisfying == 0 {
		return Result{
			Name:         name,
			Status:       StatusRefuted,
			FailureClass: FailureVacuousGuard,
			Witness: &Witness{
				Kind:           WitnessNonVacuity,
				Domain:         fmt.Sprintf("finite_chains(max_size=%d)", maxSize),
				PremisesHeld:   false,
				ConclusionHeld: false,
				Expected:       "satisfying_count > 0",
				Observed:       "0",
				Detail:         fmt.Sprintf("premises never held across %d finite function chains", totalChecked),
			},
			NonVacuity: &NonVacuityReport{
				SatisfyingCount: 0,
				TotalChecked:    totalChecked,
				Accepted:        false,
				Reason:          fmt.Sprintf("vacuous premises across %d chains", totalChecked),
			},
			Bounds:  map[string]int{"max_size": maxSize, "checked": totalChecked},
			Elapsed: time.Since(start),
		}
	}
	return Result{
		Name:   name,
		Status: StatusPassed,
		NonVacuity: &NonVacuityReport{
			SatisfyingCount: satisfying,
			TotalChecked:    totalChecked,
			Accepted:        true,
			Sample:          sample,
			Reason:          fmt.Sprintf("non-vacuous: %d/%d finite function chains satisfied premises and conclusion", satisfying, totalChecked),
		},
		Bounds:  map[string]int{"max_size": maxSize, "checked": totalChecked, "satisfying": satisfying},
		Elapsed: time.Since(start),
	}
}

// CheckGuardedBitVecLaw checks whether lhs(a, b) == rhs(a, b) on every pair in
// pairs that satisfies guard(a, b). A nil guard is treated as always true.
//
// If zero pairs satisfy guard, CheckGuardedBitVecLaw returns [StatusRefuted]
// with [FailureVacuousGuard]. If a satisfying pair yields lhs != rhs, it
// returns [StatusRefuted] with [FailureMissingPremise] and a counterexample
// witness. Invalid arguments (nil lhs/rhs or empty pairs) return
// [StatusInconclusive] with [FailureEvalError].
func CheckGuardedBitVecLaw(guard func(uint32, uint32) bool, lhs, rhs func(uint32, uint32) uint32, pairs [][2]uint32) Result {
	start := time.Now()
	const name = "guarded_bitvec_law"
	if lhs == nil || rhs == nil {
		return inconclusiveResult(name, FailureEvalError, fmt.Errorf("lhs and rhs functions must be non-nil"), start)
	}
	if len(pairs) == 0 {
		return inconclusiveResult(name, FailureEvalError, fmt.Errorf("expected at least one input pair"), start)
	}

	total := len(pairs)
	satisfying := 0
	var sample map[string]string
	for _, pair := range pairs {
		a, b := pair[0], pair[1]
		if guard != nil && !guard(a, b) {
			continue
		}
		satisfying++
		if sample == nil {
			sample = map[string]string{
				"a": formatHex32(a),
				"b": formatHex32(b),
			}
		}
		got := lhs(a, b)
		want := rhs(a, b)
		if got != want {
			return Result{
				Name:         name,
				Status:       StatusRefuted,
				FailureClass: FailureMissingPremise,
				Witness: &Witness{
					Kind:   WitnessCounterexample,
					Domain: "uint32xuint32",
					Inputs: map[string]string{
						"a": formatHex32(a),
						"b": formatHex32(b),
					},
					PremisesHeld:   true,
					ConclusionHeld: false,
					Expected:       formatHex32(want),
					Observed:       formatHex32(got),
					Detail:         fmt.Sprintf("guarded bitvec law failed at (%s, %s): lhs=%s != rhs=%s", formatHex32(a), formatHex32(b), formatHex32(got), formatHex32(want)),
				},
				NonVacuity: &NonVacuityReport{
					SatisfyingCount: satisfying,
					TotalChecked:    total,
					Accepted:        true,
					Sample:          sample,
					Reason:          "guard satisfied before refutation",
				},
				Bounds:  map[string]int{"pairs": total, "satisfying": satisfying},
				Elapsed: time.Since(start),
			}
		}
	}

	if satisfying == 0 {
		return Result{
			Name:         name,
			Status:       StatusRefuted,
			FailureClass: FailureVacuousGuard,
			Witness: &Witness{
				Kind:           WitnessNonVacuity,
				Domain:         "uint32xuint32",
				PremisesHeld:   false,
				ConclusionHeld: false,
				Expected:       "satisfying_count > 0",
				Observed:       "0",
				Detail:         fmt.Sprintf("vacuous guard accepted 0 of %d checked pairs", total),
			},
			NonVacuity: &NonVacuityReport{
				SatisfyingCount: 0,
				TotalChecked:    total,
				Accepted:        false,
				Reason:          fmt.Sprintf("vacuous guard: 0/%d inputs satisfied guard", total),
			},
			Bounds:  map[string]int{"pairs": total, "satisfying": 0},
			Elapsed: time.Since(start),
		}
	}

	return Result{
		Name:   name,
		Status: StatusPassed,
		NonVacuity: &NonVacuityReport{
			SatisfyingCount: satisfying,
			TotalChecked:    total,
			Accepted:        true,
			Sample:          sample,
			Reason:          fmt.Sprintf("non-vacuous: %d/%d inputs satisfied guard", satisfying, total),
		},
		Bounds:  map[string]int{"pairs": total, "satisfying": satisfying},
		Elapsed: time.Since(start),
	}
}

// CheckMapping compares a candidate operator candFn against a reference
// operator refFn across inputs.
//
// Any disagreement returns [StatusRefuted] with [FailureWrongMapping] and a
// concrete witness. Context cancellation/deadline expiration and evaluator
// errors always return [StatusInconclusive] with [FailureTimeout] or
// [FailureEvalError] — never [StatusRefuted] and never [StatusPassed].
func CheckMapping(refFn, candFn func(uint32, uint32) (uint32, error), inputs [][2]uint32, ctx context.Context) Result {
	start := time.Now()
	const name = "operator_mapping"
	if ctx == nil {
		ctx = context.Background()
	}
	if refFn == nil || candFn == nil {
		return inconclusiveResult(name, FailureEvalError, fmt.Errorf("reference and candidate functions must be non-nil"), start)
	}
	if len(inputs) == 0 {
		return inconclusiveResult(name, FailureEvalError, fmt.Errorf("expected at least one input pair"), start)
	}

	var sample map[string]string
	for _, pair := range inputs {
		if err := ctx.Err(); err != nil {
			return contextInconclusive(name, err, start)
		}
		a, b := pair[0], pair[1]
		want, err := refFn(a, b)
		if err != nil {
			return evalErrorInconclusive(name, "reference evaluator", err, start)
		}
		got, err := candFn(a, b)
		if err != nil {
			return evalErrorInconclusive(name, "candidate evaluator", err, start)
		}
		if err := ctx.Err(); err != nil {
			return contextInconclusive(name, err, start)
		}
		if sample == nil {
			sample = map[string]string{
				"a": formatHex32(a),
				"b": formatHex32(b),
			}
		}
		if got != want {
			return Result{
				Name:         name,
				Status:       StatusRefuted,
				FailureClass: FailureWrongMapping,
				Witness: &Witness{
					Kind:   WitnessCounterexample,
					Domain: "uint32xuint32",
					Inputs: map[string]string{
						"a": formatHex32(a),
						"b": formatHex32(b),
					},
					PremisesHeld:   true,
					ConclusionHeld: false,
					Expected:       formatHex32(want),
					Observed:       formatHex32(got),
					Detail:         fmt.Sprintf("operator mapping mismatch at (%s, %s): expected %s, observed %s", formatHex32(a), formatHex32(b), formatHex32(want), formatHex32(got)),
				},
				Bounds:  map[string]int{"inputs": len(inputs)},
				Elapsed: time.Since(start),
			}
		}
	}

	return Result{
		Name:   name,
		Status: StatusPassed,
		NonVacuity: &NonVacuityReport{
			SatisfyingCount: len(inputs),
			TotalChecked:    len(inputs),
			Accepted:        true,
			Sample:          sample,
			Reason:          fmt.Sprintf("all %d inputs matched reference mapping", len(inputs)),
		},
		Bounds:  map[string]int{"inputs": len(inputs)},
		Elapsed: time.Since(start),
	}
}

// PredictiveSystem models a deterministic transition machine over binary
// observations (false/true) with nonnegative integer token weights, matching
// Predictive.Machine in ct/exp/predictive/Predictive.lean.
type PredictiveSystem struct {
	Name   string   `json:"name"`
	States int      `json:"states"`
	Weight [][2]int `json:"weight"` // Weight[s][0] = weight(s, false), Weight[s][1] = weight(s, true)
	Next   [][2]int `json:"next"`   // Next[s][0] = next(s, false), Next[s][1] = next(s, true)
}

// Validate checks that sys has valid state counts, nonnegative weights, and
// in-range transition targets.
func (sys PredictiveSystem) Validate() error {
	if sys.States <= 0 {
		return fmt.Errorf("invalid state count %d: expected > 0", sys.States)
	}
	if len(sys.Weight) != sys.States {
		return fmt.Errorf("weight table length %d does not match states %d", len(sys.Weight), sys.States)
	}
	if len(sys.Next) != sys.States {
		return fmt.Errorf("next table length %d does not match states %d", len(sys.Next), sys.States)
	}
	for s := 0; s < sys.States; s++ {
		for sym := 0; sym < 2; sym++ {
			if sys.Weight[s][sym] < 0 {
				return fmt.Errorf("negative weight at state %d symbol %d: %d", s, sym, sys.Weight[s][sym])
			}
			nxt := sys.Next[s][sym]
			if nxt < 0 || nxt >= sys.States {
				return fmt.Errorf("transition target %d out of range [0,%d) at state %d symbol %d", nxt, sys.States, s, sym)
			}
		}
	}
	return nil
}

// Mass computes the product of token weights along trace starting from state s,
// matching Predictive.Machine.mass.
func (sys PredictiveSystem) Mass(s int, trace []bool) (uint64, error) {
	if err := sys.Validate(); err != nil {
		return 0, err
	}
	if s < 0 || s >= sys.States {
		return 0, fmt.Errorf("state %d out of range [0,%d)", s, sys.States)
	}
	var m uint64 = 1
	cur := s
	for _, b := range trace {
		sym := 0
		if b {
			sym = 1
		}
		w := uint64(sys.Weight[cur][sym])
		if w == 0 {
			return 0, nil
		}
		if m > math.MaxUint64/w {
			return 0, fmt.Errorf("mass overflow at state %d", cur)
		}
		m *= w
		cur = sys.Next[cur][sym]
	}
	return m, nil
}

// FindDistinguishingSuffix runs breadth-first search over positive-weight
// product transitions to find a shortest trace w such that
// sys.Mass(s1, w) != sys.Mass(s2, w). If maxDepth <= 0, the search explores
// the complete product graph (depth up to States*States), making a false return
// an exact proof of predictive equivalence across all finite traces.
func (sys PredictiveSystem) FindDistinguishingSuffix(s1, s2, maxDepth int) ([]bool, bool, error) {
	if err := sys.Validate(); err != nil {
		return nil, false, err
	}
	if s1 < 0 || s1 >= sys.States || s2 < 0 || s2 >= sys.States {
		return nil, false, fmt.Errorf("states (%d, %d) out of range [0,%d)", s1, s2, sys.States)
	}
	if maxDepth <= 0 {
		maxDepth = sys.States * sys.States
	}
	type node struct {
		u, v   int
		prefix []bool
	}
	visited := make(map[[2]int]bool, sys.States*sys.States)
	visited[[2]int{s1, s2}] = true
	queue := []node{{u: s1, v: s2}}

	for len(queue) > 0 {
		cur := queue[0]
		queue = queue[1:]
		if len(cur.prefix) >= maxDepth {
			continue
		}
		for sym := 0; sym < 2; sym++ {
			b := sym == 1
			w1 := sys.Weight[cur.u][sym]
			w2 := sys.Weight[cur.v][sym]
			if w1 != w2 {
				suffix := make([]bool, len(cur.prefix)+1)
				copy(suffix, cur.prefix)
				suffix[len(cur.prefix)] = b
				return suffix, true, nil
			}
			if w1 == 0 {
				continue
			}
			nu := sys.Next[cur.u][sym]
			nv := sys.Next[cur.v][sym]
			key := [2]int{nu, nv}
			if !visited[key] {
				visited[key] = true
				nextPrefix := make([]bool, len(cur.prefix)+1)
				copy(nextPrefix, cur.prefix)
				nextPrefix[len(cur.prefix)] = b
				queue = append(queue, node{u: nu, v: nv, prefix: nextPrefix})
			}
		}
	}
	return nil, false, nil
}

// ForkSystem returns the 3-state Predictive.fork fixture from
// ct/exp/predictive/Predictive.lean: states 0 and 1 have identical 1-step
// weights but are separated by the distinguishing suffix [false, false].
func ForkSystem() PredictiveSystem {
	return PredictiveSystem{
		Name:   "fork",
		States: 3,
		Weight: [][2]int{
			{1, 0}, // state 0: emits false
			{1, 0}, // state 1: emits false
			{0, 1}, // state 2: emits true
		},
		Next: [][2]int{
			{0, 0}, // state 0 stays at 0
			{2, 2}, // state 1 moves to 2
			{2, 2}, // state 2 stays at 2
		},
	}
}

// HiddenSystem returns the 3-state Predictive.hidden fixture from
// ct/exp/predictive/Predictive.lean: states 0 and 1 are predictively
// equivalent (same 0 1) even though weight(0, true) == 0 masks diverging
// transitions next(0, true) = 0 and next(1, true) = 2.
func HiddenSystem() PredictiveSystem {
	return PredictiveSystem{
		Name:   "hidden",
		States: 3,
		Weight: [][2]int{
			{1, 0},
			{1, 0},
			{0, 1},
		},
		Next: [][2]int{
			{0, 0}, // false -> 0, true -> 0
			{1, 2}, // false -> 1, true -> 2 (hidden behind weight 0)
			{2, 2}, // false -> 2, true -> 2
		},
	}
}

// CheckPredictiveEquivalence tests whether states s1 and s2 of sys have equal
// word masses across all finite traces.
//
// If trace is non-empty, it is evaluated first as a candidate witness; if trace
// does not separate s1 and s2 (or is empty), an exact BFS over positive-weight
// product transitions searches for a shortest distinguishing suffix so
// non-equivalent states are never falsely reported as [StatusPassed].
func CheckPredictiveEquivalence(sys PredictiveSystem, s1, s2 int, trace []bool) Result {
	start := time.Now()
	const name = "predictive_equivalence"
	if err := sys.Validate(); err != nil {
		return inconclusiveResult(name, FailureEvalError, fmt.Errorf("invalid predictive system: %w", err), start)
	}
	if s1 < 0 || s1 >= sys.States || s2 < 0 || s2 >= sys.States {
		return inconclusiveResult(name, FailureEvalError, fmt.Errorf("states (%d, %d) out of range [0,%d)", s1, s2, sys.States), start)
	}
	domain := sys.Name
	if domain == "" {
		domain = fmt.Sprintf("PredictiveSystem(%d)", sys.States)
	}

	if len(trace) > 0 {
		m1, err := sys.Mass(s1, trace)
		if err != nil {
			return inconclusiveResult(name, FailureEvalError, fmt.Errorf("mass(%d): %w", s1, err), start)
		}
		m2, err := sys.Mass(s2, trace)
		if err != nil {
			return inconclusiveResult(name, FailureEvalError, fmt.Errorf("mass(%d): %w", s2, err), start)
		}
		if m1 != m2 {
			suffix := slices.Clone(trace)
			return Result{
				Name:         name,
				Status:       StatusRefuted,
				FailureClass: FailureDistinguishingSuffix,
				Witness: &Witness{
					Kind:   WitnessDistinguishingSuffix,
					Domain: domain,
					Inputs: map[string]string{
						"s1":    strconv.Itoa(s1),
						"s2":    strconv.Itoa(s2),
						"trace": formatBoolSlice(suffix),
					},
					PremisesHeld:   true,
					ConclusionHeld: false,
					Expected:       strconv.FormatUint(m1, 10),
					Observed:       strconv.FormatUint(m2, 10),
					Suffix:         suffix,
					Detail:         fmt.Sprintf("states %d and %d separated by suffix %s: mass(%d)=%d != mass(%d)=%d", s1, s2, formatBoolSlice(suffix), s1, m1, s2, m2),
				},
				Bounds:  map[string]int{"states": sys.States, "suffix_len": len(suffix)},
				Elapsed: time.Since(start),
			}
		}
	}

	suffix, found, err := sys.FindDistinguishingSuffix(s1, s2, 0)
	if err != nil {
		return inconclusiveResult(name, FailureEvalError, err, start)
	}
	if found {
		m1, err := sys.Mass(s1, suffix)
		if err != nil {
			return inconclusiveResult(name, FailureEvalError, err, start)
		}
		m2, err := sys.Mass(s2, suffix)
		if err != nil {
			return inconclusiveResult(name, FailureEvalError, err, start)
		}
		return Result{
			Name:         name,
			Status:       StatusRefuted,
			FailureClass: FailureDistinguishingSuffix,
			Witness: &Witness{
				Kind:   WitnessDistinguishingSuffix,
				Domain: domain,
				Inputs: map[string]string{
					"s1":    strconv.Itoa(s1),
					"s2":    strconv.Itoa(s2),
					"trace": formatBoolSlice(suffix),
				},
				PremisesHeld:   true,
				ConclusionHeld: false,
				Expected:       strconv.FormatUint(m1, 10),
				Observed:       strconv.FormatUint(m2, 10),
				Suffix:         suffix,
				Detail:         fmt.Sprintf("states %d and %d separated by shortest suffix %s: mass(%d)=%d != mass(%d)=%d", s1, s2, formatBoolSlice(suffix), s1, m1, s2, m2),
			},
			Bounds:  map[string]int{"states": sys.States, "suffix_len": len(suffix)},
			Elapsed: time.Since(start),
		}
	}

	sample := map[string]string{
		"s1": strconv.Itoa(s1),
		"s2": strconv.Itoa(s2),
	}
	if len(trace) > 0 {
		sample["trace"] = formatBoolSlice(trace)
	}
	return Result{
		Name:   name,
		Status: StatusPassed,
		NonVacuity: &NonVacuityReport{
			SatisfyingCount: 1,
			TotalChecked:    sys.States * sys.States,
			Accepted:        true,
			Sample:          sample,
			Reason:          fmt.Sprintf("states %d and %d are predictively equivalent across all finite traces", s1, s2),
		},
		Bounds:  map[string]int{"states": sys.States, "max_product_pairs": sys.States * sys.States},
		Elapsed: time.Since(start),
	}
}

// BinaryDiagramTables returns a fresh copy of the finite Binary diagram tables
// matching pbe/exp/equality/cmd/binary/testdata/binary.json:
//
//   - joint:   Tree(27)    -> Law(15)
//   - support: Tree(27)    -> Support(15)
//   - decode:  Support(15) -> Law(15)
//   - first:   Law(15)     -> Prediction(3)
//   - root:    Tree(27)    -> Prediction(3)
func BinaryDiagramTables() map[string][]int {
	return map[string][]int{
		"decode":  {0, 2, 1, 12, 3, 9, 6, 14, 5, 11, 8, 13, 4, 10, 7},
		"first":   {0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2},
		"joint":   {0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 12, 13, 14, 12, 13, 14},
		"root":    {0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2},
		"support": {0, 0, 0, 2, 2, 2, 1, 1, 1, 4, 12, 8, 6, 14, 10, 5, 13, 9, 3, 11, 7, 3, 11, 7, 3, 11, 7},
	}
}

// CheckEqualityLaw verifies that two table composition paths agree on every
// input x in the domain of the starting tables.
//
// Paths are given in forward (diagrammatic) order: ["support", "decode", "first"]
// evaluates first[decode[support[x]]]. Any disagreement returns [StatusRefuted]
// with [FailureInvalidExplanation]. Missing tables, mismatched starting domains,
// or out-of-range table entries return [StatusInconclusive] with
// [FailureEvalError].
func CheckEqualityLaw(tables map[string][]int, lhsPath, rhsPath []string) Result {
	start := time.Now()
	const name = "equality_table_law"
	if len(lhsPath) == 0 || len(rhsPath) == 0 {
		return inconclusiveResult(name, FailureEvalError, fmt.Errorf("lhsPath and rhsPath must be non-empty"), start)
	}
	for _, p := range [][]string{lhsPath, rhsPath} {
		for _, step := range p {
			if _, ok := tables[step]; !ok {
				return inconclusiveResult(name, FailureEvalError, fmt.Errorf("unknown table %q", step), start)
			}
		}
	}
	domSize := len(tables[lhsPath[0]])
	if domSize == 0 {
		return inconclusiveResult(name, FailureEvalError, fmt.Errorf("starting table %q is empty", lhsPath[0]), start)
	}
	if rhsDom := len(tables[rhsPath[0]]); rhsDom != domSize {
		return inconclusiveResult(name, FailureEvalError, fmt.Errorf("starting domain mismatch: %s has %d entries, %s has %d entries", lhsPath[0], domSize, rhsPath[0], rhsDom), start)
	}

	evalPath := func(path []string, x int) (int, error) {
		cur := x
		for _, step := range path {
			tbl := tables[step]
			if cur < 0 || cur >= len(tbl) {
				return 0, fmt.Errorf("table %q index %d out of range [0,%d)", step, cur, len(tbl))
			}
			cur = tbl[cur]
		}
		return cur, nil
	}

	lhsDesc := strings.Join(lhsPath, " -> ")
	rhsDesc := strings.Join(rhsPath, " -> ")
	firstVal := 0
	for x := 0; x < domSize; x++ {
		lv, err := evalPath(lhsPath, x)
		if err != nil {
			return inconclusiveResult(name, FailureEvalError, fmt.Errorf("evaluate lhs path at x=%d: %w", x, err), start)
		}
		rv, err := evalPath(rhsPath, x)
		if err != nil {
			return inconclusiveResult(name, FailureEvalError, fmt.Errorf("evaluate rhs path at x=%d: %w", x, err), start)
		}
		if x == 0 {
			firstVal = lv
		}
		if lv != rv {
			return Result{
				Name:         name,
				Status:       StatusRefuted,
				FailureClass: FailureInvalidExplanation,
				Witness: &Witness{
					Kind:   WitnessCounterexample,
					Domain: fmt.Sprintf("Fin(%d)", domSize),
					Inputs: map[string]string{
						"x":        strconv.Itoa(x),
						"lhs_path": lhsDesc,
						"rhs_path": rhsDesc,
					},
					PremisesHeld:   true,
					ConclusionHeld: false,
					Expected:       strconv.Itoa(rv),
					Observed:       strconv.Itoa(lv),
					Detail:         fmt.Sprintf("table equation (%s) = (%s) failed at x=%d: lhs=%d != rhs=%d", lhsDesc, rhsDesc, x, lv, rv),
				},
				Bounds:  map[string]int{"domain": domSize},
				Elapsed: time.Since(start),
			}
		}
	}

	return Result{
		Name:   name,
		Status: StatusPassed,
		NonVacuity: &NonVacuityReport{
			SatisfyingCount: domSize,
			TotalChecked:    domSize,
			Accepted:        true,
			Sample: map[string]string{
				"x":     "0",
				"value": strconv.Itoa(firstVal),
			},
			Reason: fmt.Sprintf("equation (%s) = (%s) held on all %d domain elements", lhsDesc, rhsDesc, domSize),
		},
		Bounds:  map[string]int{"domain": domSize},
		Elapsed: time.Since(start),
	}
}

// CheckKernelPolicy enforces kernel verification controls against stale worker
// results, sorry/sorryAx usage, disallowed axioms under allowed, and kernel
// rejection statuses.
//
// Recognized passing statuses are "proved" and "external_verifier_passed".
// "timeout" returns [StatusInconclusive] with [FailureTimeout], and
// "unchecked" or unknown statuses return [StatusInconclusive] with
// [FailureEvalError].
func CheckKernelPolicy(status string, axiomNames []string, hasSorry bool, stale bool, allowed axioms.AxiomPolicy) Result {
	start := time.Now()
	const name = "kernel_policy"
	inputs := map[string]string{
		"status":    status,
		"has_sorry": strconv.FormatBool(hasSorry),
		"stale":     strconv.FormatBool(stale),
	}
	if len(axiomNames) > 0 {
		sorted := slices.Clone(axiomNames)
		slices.Sort(sorted)
		inputs["axioms"] = strings.Join(sorted, ", ")
	}

	if stale {
		return Result{
			Name:         name,
			Status:       StatusRefuted,
			FailureClass: FailureStaleResult,
			Witness: &Witness{
				Kind:           WitnessKernelRejection,
				Domain:         "kernel_policy",
				Inputs:         inputs,
				PremisesHeld:   true,
				ConclusionHeld: false,
				Expected:       "fresh_inputs",
				Observed:       "stale",
				Detail:         "worker result rejected because project inputs changed since session opened",
			},
			Elapsed: time.Since(start),
		}
	}

	if hasSorry || status == "sorry" || slices.Contains(axiomNames, "sorryAx") {
		return Result{
			Name:         name,
			Status:       StatusRefuted,
			FailureClass: FailureSorry,
			Witness: &Witness{
				Kind:           WitnessKernelRejection,
				Domain:         "kernel_policy",
				Inputs:         inputs,
				PremisesHeld:   true,
				ConclusionHeld: false,
				Expected:       "no sorry / sorryAx",
				Observed:       "sorry",
				Detail:         "proof rejected because it depends on sorry or sorryAx",
			},
			Elapsed: time.Since(start),
		}
	}

	if bad := allowed.Disallowed(axiomNames); len(bad) > 0 {
		return Result{
			Name:         name,
			Status:       StatusRefuted,
			FailureClass: FailureInvalidExplanation,
			Witness: &Witness{
				Kind:           WitnessKernelRejection,
				Domain:         "kernel_policy",
				Inputs:         inputs,
				PremisesHeld:   true,
				ConclusionHeld: false,
				Expected:       "allowed_axioms_only",
				Observed:       strings.Join(bad, ", "),
				Detail:         allowed.Check(axiomNames).Error(),
			},
			Elapsed: time.Since(start),
		}
	}

	switch status {
	case "proved", "external_verifier_passed":
		return Result{
			Name:   name,
			Status: StatusPassed,
			NonVacuity: &NonVacuityReport{
				SatisfyingCount: 1,
				TotalChecked:    1,
				Accepted:        true,
				Sample:          inputs,
				Reason:          "kernel verified proof with permitted axioms and fresh inputs",
			},
			Elapsed: time.Since(start),
		}
	case "invalid_proof", "ill_typed", "not_proposition", "proposition", "refuted", "external_verifier_failed":
		return Result{
			Name:         name,
			Status:       StatusRefuted,
			FailureClass: FailureInvalidExplanation,
			Witness: &Witness{
				Kind:           WitnessKernelRejection,
				Domain:         "kernel_policy",
				Inputs:         inputs,
				PremisesHeld:   true,
				ConclusionHeld: false,
				Expected:       "proved",
				Observed:       status,
				Detail:         fmt.Sprintf("kernel rejected candidate with status %q", status),
			},
			Elapsed: time.Since(start),
		}
	case "timeout":
		return inconclusiveResult(name, FailureTimeout, fmt.Errorf("kernel checker timed out"), start)
	default:
		return inconclusiveResult(name, FailureEvalError, fmt.Errorf("no kernel verdict for status %q", status), start)
	}
}

// RunPairedControls executes all paired clean-control vs. seeded-defect checks:
// missing_premise, vacuous_guard, wrong_mapping, stale_result, sorry,
// distinguishing_suffix, and equality_mutation.
func RunPairedControls(ctx context.Context) []PairedControlResult {
	if ctx == nil {
		ctx = context.Background()
	}
	pairs := defaultBitVecPairs()
	policy := axioms.CoreAxiomPolicy()

	// 1. Missing premise: left cancellation with vs. without Surjective(g).
	missingPremiseClean := SearchLeftCancel(ctx, 3, true)
	missingPremiseMut := SearchLeftCancel(ctx, 3, false)

	// 2. Vacuous guard: non-vacuous guarded uint32 midpoint vs. always-false guard.
	midpointNaive := func(a, b uint32) uint32 { return (a + b) / 2 }
	midpointExact := func(a, b uint32) uint32 { return uint32((uint64(a) + uint64(b)) / 2) }
	midpointGuard := func(a, b uint32) bool { return a+b >= a }
	vacuousGuard := func(a, b uint32) bool { return a < b && b < a }
	vacuousClean := CheckGuardedBitVecLaw(midpointGuard, midpointNaive, midpointExact, pairs)
	vacuousMut := CheckGuardedBitVecLaw(vacuousGuard, midpointNaive, midpointExact, pairs)

	// 3. Wrong operator mapping: bitwise AND vs. swapped bitwise OR.
	refAnd := func(a, b uint32) (uint32, error) { return a & b, nil }
	candAnd := func(a, b uint32) (uint32, error) { return a & b, nil }
	candOr := func(a, b uint32) (uint32, error) { return a | b, nil }
	mappingClean := CheckMapping(refAnd, candAnd, pairs, ctx)
	mappingMut := CheckMapping(refAnd, candOr, pairs, ctx)

	// 4. Stale worker result: fresh vs. stale kernel result.
	staleClean := CheckKernelPolicy("proved", []string{"propext", "Quot.sound"}, false, false, policy)
	staleMut := CheckKernelPolicy("proved", []string{"propext", "Quot.sound"}, false, true, policy)

	// 5. Sorry proof: clean 0-axiom proof vs. sorry proof.
	sorryClean := CheckKernelPolicy("proved", nil, false, false, policy)
	sorryMut := CheckKernelPolicy("sorry", []string{"sorryAx"}, true, false, policy)

	// 6. Predictive distinguishing suffix: hidden (equivalent 0,1) vs. fork (separated by [false,false]).
	predClean := CheckPredictiveEquivalence(HiddenSystem(), 0, 1, []bool{false, false})
	predMut := CheckPredictiveEquivalence(ForkSystem(), 0, 1, []bool{false, false})

	// 7. Equality table mutation: valid Binary diagram equation vs. mutated decode table.
	cleanTables := BinaryDiagramTables()
	mutTables := BinaryDiagramTables()
	mutTables["decode"][0] = 12 // flips first[decode[support[0]]] from 0 to 2
	lhsPath := []string{"support", "decode", "first"}
	rhsPath := []string{"root"}
	eqClean := CheckEqualityLaw(cleanTables, lhsPath, rhsPath)
	eqMut := CheckEqualityLaw(mutTables, lhsPath, rhsPath)

	return []PairedControlResult{
		pairControl("missing_premise", missingPremiseClean, missingPremiseMut, FailureMissingPremise,
			"Injective(f∘g) ∧ Surjective(g) -> Injective(f) vs. missing Surjective(g)"),
		pairControl("vacuous_guard", vacuousClean, vacuousMut, FailureVacuousGuard,
			"non-vacuous uint32 midpoint guard vs. unsatisfiable guard"),
		pairControl("wrong_mapping", mappingClean, mappingMut, FailureWrongMapping,
			"exact bitwise AND mapping vs. swapped bitwise OR mapping"),
		pairControl("stale_result", staleClean, staleMut, FailureStaleResult,
			"fresh kernel-verified result vs. stale worker result"),
		pairControl("sorry", sorryClean, sorryMut, FailureSorry,
			"clean kernel-verified proof vs. proof containing sorry/sorryAx"),
		pairControl("distinguishing_suffix", predClean, predMut, FailureDistinguishingSuffix,
			"Predictive.hidden equivalent states (0,1) vs. Predictive.fork separated by [false,false]"),
		pairControl("equality_mutation", eqClean, eqMut, FailureInvalidExplanation,
			"Binary diagram equation support->decode->first = root vs. mutated decode table"),
	}
}

// VerifyTimeoutInconclusive executes a mapping evaluation under an expired
// deadline and verifies the soundness rule that timeouts return
// [StatusInconclusive] with [FailureTimeout] (never [StatusRefuted] and never
// [StatusPassed]).
//
// When the soundness rule holds, the returned Result has
// Status == StatusInconclusive, FailureClass == FailureTimeout,
// ExpectedFailure == FailureTimeout, and Detected == true.
func VerifyTimeoutInconclusive(ctx context.Context) Result {
	start := time.Now()
	if ctx == nil {
		ctx = context.Background()
	}
	tctx, cancel := context.WithDeadline(ctx, time.Now().Add(-time.Second))
	defer cancel()

	refFn := func(a, b uint32) (uint32, error) { return a & b, nil }
	candFn := func(a, b uint32) (uint32, error) { return a | b, nil } // intentionally wrong; must STILL be inconclusive on timeout
	r := CheckMapping(refFn, candFn, [][2]uint32{{1, 2}}, tctx)
	r.Name = "timeout_inconclusive"
	r.ExpectedFailure = FailureTimeout
	r.Elapsed = time.Since(start)
	if r.Status == StatusInconclusive && r.FailureClass == FailureTimeout {
		r.Detected = true
		return r
	}
	origStatus := r.Status
	r.Status = StatusError
	r.Detected = false
	r.Diagnostics = fmt.Sprintf("soundness violation: timeout returned status=%q failure_class=%q", origStatus, r.FailureClass)
	return r
}

func pairControl(name string, clean, mut Result, expected FailureClass, notes string) PairedControlResult {
	clean.ObligationID = name + "/clean"
	clean.IsMutation = false
	mut.ObligationID = name + "/mutation"
	mut.IsMutation = true
	mut.ExpectedFailure = expected
	mut.Detected = mut.Status == StatusRefuted && mut.FailureClass == expected
	return PairedControlResult{
		ControlName: name,
		Clean:       clean,
		Mutation:    mut,
		Passed:      clean.Status == StatusPassed && mut.Status == StatusRefuted && mut.Detected,
		Notes:       notes,
	}
}

func defaultBitVecPairs() [][2]uint32 {
	vals := []uint32{
		0, 1, 2, 3, 7, 8, 15, 16, 255,
		0x7fffffff, 0x80000000, 0x80000001, 0xfffffffe, 0xffffffff,
	}
	pairs := make([][2]uint32, 0, len(vals)*len(vals))
	for _, a := range vals {
		for _, b := range vals {
			pairs = append(pairs, [2]uint32{a, b})
		}
	}
	return pairs
}

func contextInconclusive(name string, err error, start time.Time) Result {
	if errors.Is(err, context.DeadlineExceeded) {
		return inconclusiveResult(name, FailureTimeout, fmt.Errorf("evaluation timed out: %w", err), start)
	}
	return inconclusiveResult(name, FailureEvalError, fmt.Errorf("evaluation canceled: %w", err), start)
}

func evalErrorInconclusive(name, role string, err error, start time.Time) Result {
	if errors.Is(err, context.DeadlineExceeded) {
		return inconclusiveResult(name, FailureTimeout, fmt.Errorf("%s timed out: %w", role, err), start)
	}
	return inconclusiveResult(name, FailureEvalError, fmt.Errorf("%s error: %w", role, err), start)
}

func formatHex32(v uint32) string {
	return fmt.Sprintf("0x%08x", v)
}

func formatIntSlice(xs []int) string {
	parts := make([]string, len(xs))
	for i, x := range xs {
		parts[i] = strconv.Itoa(x)
	}
	return "[" + strings.Join(parts, ",") + "]"
}

func formatBoolSlice(bs []bool) string {
	parts := make([]string, len(bs))
	for i, b := range bs {
		parts[i] = strconv.FormatBool(b)
	}
	return "[" + strings.Join(parts, ",") + "]"
}
