package fuzztape

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"maps"
	"math/rand/v2"
	"os"
	"slices"

	ft "github.com/tmc/fuzztape"
	ftcorpus "github.com/tmc/fuzztape/corpus"
	"github.com/tmc/golean/exp/challenge"
	"github.com/tmc/golean/exp/proofstate"
)

// ProofTraceSchema is the versioned JSON schema identifier shared with
// golean.prooftrace/v1 artifacts.
const ProofTraceSchema = "golean.prooftrace/v1"

// GeneratorRev identifies the typed generator encoding version recorded in
// challenge.TapeLink records.
const GeneratorRev = "exp/fuzztape/v1"

// TapeRef mirrors the compact fuzztape reference carried by golean.prooftrace/v1
// JSON trace artifacts.
type TapeRef struct {
	CorpusPath  string `json:"corpus_path"`
	ReplayToken string `json:"replay_token"`
	SHA256      string `json:"sha256"`
}

// TraceArtifact links a challenge verdict, optional proofstate binding, and
// fuzztape original/reduced tapes in a JSON format compatible with
// golean.prooftrace/v1.
type TraceArtifact struct {
	Schema      string              `json:"schema"`
	ID          string              `json:"id"`
	Goal        string              `json:"goal,omitempty"`
	Binding     *proofstate.Binding `json:"binding,omitempty"`
	FuzztapeRef *TapeRef            `json:"fuzztape_ref,omitempty"`
	Tape        *challenge.TapeLink `json:"tape,omitempty"`
	Challenge   *challenge.Result   `json:"challenge,omitempty"`
}

// BuildTraceArtifact constructs a TraceArtifact from a TapeLink and challenge
// result, populating FuzztapeRef from the reduced tape when present.
func BuildTraceArtifact(id, goal string, binding *proofstate.Binding, link *challenge.TapeLink, res *challenge.Result) TraceArtifact {
	art := TraceArtifact{
		Schema:    ProofTraceSchema,
		ID:        id,
		Goal:      goal,
		Binding:   binding,
		Tape:      link,
		Challenge: res,
	}
	if link != nil {
		sha := link.ReducedSHA256
		if sha == "" {
			sha = link.OriginalSHA256
		}
		art.FuzztapeRef = &TapeRef{
			CorpusPath:  link.CorpusPath,
			ReplayToken: link.ReplayToken,
			SHA256:      sha,
		}
	}
	return art
}

// WriteTraceArtifact marshals art to indented JSON at path.
func WriteTraceArtifact(path string, art TraceArtifact) error {
	b, err := json.MarshalIndent(art, "", "  ")
	if err != nil {
		return fmt.Errorf("marshal trace artifact: %w", err)
	}
	if err := os.WriteFile(path, append(b, '\n'), 0600); err != nil {
		return fmt.Errorf("write trace artifact %s: %w", path, err)
	}
	return nil
}

// ReadTraceArtifact decodes a JSON TraceArtifact from path.
func ReadTraceArtifact(path string) (TraceArtifact, error) {
	b, err := os.ReadFile(path)
	if err != nil {
		return TraceArtifact{}, fmt.Errorf("read trace artifact %s: %w", path, err)
	}
	var art TraceArtifact
	if err := json.Unmarshal(b, &art); err != nil {
		return TraceArtifact{}, fmt.Errorf("decode trace artifact %s: %w", path, err)
	}
	return art, nil
}

// FiniteFuncPair holds composable finite functions g : A -> B and f : B -> C.
type FiniteFuncPair struct {
	F challenge.FiniteFunc
	G challenge.FiniteFunc
}

// DomainSum returns |A| + |B| + |C| as a size measure for countermodel shrinking.
func (p FiniteFuncPair) DomainSum() int {
	return p.G.DomainSize + p.F.DomainSize + p.F.CodomainSize
}

// GenFiniteFuncPair returns a typed fuzztape generator for composable finite
// function pairs g : A -> B, f : B -> C with domain/codomain sizes in [1, maxSize].
func GenFiniteFuncPair(maxSize int) ft.Gen[FiniteFuncPair] {
	sizeGen := ft.IntRange(1, maxSize)
	return func(t *ft.Tape) FiniteFuncPair {
		var a, b, c int
		t.Span("dims", func() {
			a = sizeGen(t)
			b = sizeGen(t)
			c = sizeGen(t)
		})
		gMap := make([]int, a)
		t.Span("g", func() {
			for i := range gMap {
				t.Span("elem", func() {
					gMap[i] = t.IntN(b)
				})
			}
		})
		fMap := make([]int, b)
		t.Span("f", func() {
			for i := range fMap {
				t.Span("elem", func() {
					fMap[i] = t.IntN(c)
				})
			}
		})
		return FiniteFuncPair{
			G: challenge.FiniteFunc{DomainSize: a, CodomainSize: b, Map: gMap},
			F: challenge.FiniteFunc{DomainSize: b, CodomainSize: c, Map: fMap},
		}
	}
}

// GenBitVecPair returns a typed fuzztape generator for (uint32, uint32) pairs,
// inheriting fuzztape's boundary skew toward overflow values and zero shrinking.
func GenBitVecPair() ft.Gen[[2]uint32] {
	u32 := ft.Uint32()
	return func(t *ft.Tape) [2]uint32 {
		return [2]uint32{u32(t), u32(t)}
	}
}

// GenBoolTrace returns a typed fuzztape generator for non-empty boolean traces
// of length in [1, maxLen].
func GenBoolTrace(maxLen int) ft.Gen[[]bool] {
	lenGen := ft.IntRange(1, maxLen)
	return func(t *ft.Tape) []bool {
		var out []bool
		t.Span("trace", func() {
			n := lenGen(t)
			out = make([]bool, n)
			for i := range out {
				t.Span("step", func() {
					out[i] = t.Bool()
				})
			}
		})
		return out
	}
}

// TableMutation describes a single-entry mutation to a Binary diagram table.
type TableMutation struct {
	Table string
	Index int
	Value int
}

var binaryTableNames = []string{"decode", "first", "joint", "root", "support"}

var binaryTableCodomains = map[string]int{
	"decode":  15,
	"first":   3,
	"joint":   15,
	"root":    3,
	"support": 15,
}

// GenTableMutation returns a typed fuzztape generator proposing a single-entry
// mutation to one of the Binary diagram tables.
func GenTableMutation(tables map[string][]int) ft.Gen[TableMutation] {
	return func(t *ft.Tape) TableMutation {
		name := ft.Pick(t, binaryTableNames)
		tbl := tables[name]
		idx := t.IntN(len(tbl))
		cod := binaryTableCodomains[name]
		val := t.IntN(cod)
		return TableMutation{Table: name, Index: idx, Value: val}
	}
}

// CloneTables returns a deep copy of a table map.
func CloneTables(tables map[string][]int) map[string][]int {
	out := make(map[string][]int, len(tables))
	for k, v := range tables {
		out[k] = slices.Clone(v)
	}
	return out
}

// RefutationOutcome records the full discovery, shrinking, corpus persistence,
// replay token, and independent replay result for one refutation search.
type RefutationOutcome[V any] struct {
	Found          bool
	Attempts       int
	OriginalInput  V
	ReducedInput   V
	OriginalTape   []byte
	ReducedTape    []byte
	OriginalResult challenge.Result
	ReducedResult  challenge.Result
	ReplayResult   challenge.Result
	ReplayToken    string
	OriginalCorpus string
	ReducedCorpus  string
	TapeLink       *challenge.TapeLink
	Trace          TraceArtifact
	NonVacuity     *challenge.NonVacuityReport
}

// RefuteTyped searches for a falsifying input using gen and eval, shrinks any
// found tape via fuzztape.Machine.Shrink with a failure-preserving predicate,
// saves both original and reduced tapes in fuzztape/corpus format under
// corpusDir, encodes a replay token, builds a challenge.TapeLink and
// TraceArtifact, and independently replays the reduced input.
func RefuteTyped[V any](
	testName string,
	seed uint64,
	attempts int,
	tapeSize int,
	corpusDir string,
	gen ft.Gen[V],
	eval func(V) challenge.Result,
	preserve func(challenge.Result) bool,
) (RefutationOutcome[V], error) {
	if attempts <= 0 {
		attempts = 512
	}
	if tapeSize <= 0 {
		tapeSize = 48
	}

	// Build a single-op fuzztape.Machine whose op decodes V from the tape and
	// fails iff preserve(eval(v)) holds.
	var lastVal V
	var lastRes challenge.Result
	m := ft.Machine[struct{}]{
		Name:   testName,
		MaxOps: 1,
		Init:   func(*ft.T) struct{} { return struct{}{} },
		Ops: []ft.Op[struct{}]{{
			Name: "refute",
			Apply: func(t *ft.T, _ struct{}) {
				v := gen(t.Tape)
				r := eval(v)
				lastVal = v
				lastRes = r
				if preserve(r) {
					t.Fatalf("falsified: class=%s detail=%s", r.FailureClass, witnessDetail(r))
				}
			},
		}},
	}

	rng := rand.New(rand.NewPCG(seed, seed^0x9e3779b97f4a7c15))
	var out RefutationOutcome[V]
	var satisfying int
	var sample map[string]string

	for i := 1; i <= attempts; i++ {
		buf := make([]byte, tapeSize)
		for j := range buf {
			buf[j] = byte(rng.Uint32())
		}
		res := m.Exec(buf)
		out.Attempts = i
		if res.Failure != nil {
			origVal := lastVal
			origRes := lastRes
			if !preserve(origRes) {
				return out, fmt.Errorf("machine failed without satisfying preserve predicate")
			}

			// Shrink with explicit failure-preserving predicate so shrinking
			// never drops premises or drifts into a different failure class.
			reducedTape := m.Shrink(buf, func(r ft.Result) bool {
				return r.Failure != nil && preserve(lastRes)
			})

			// Decode and independently evaluate the reduced tape.
			replayExec := m.Exec(reducedTape)
			if replayExec.Failure == nil || !preserve(lastRes) {
				return out, fmt.Errorf("shrunk tape failed to preserve failure predicate on replay")
			}
			reducedVal := lastVal
			reducedRes := lastRes

			// Independent replay directly through the evaluator (bypassing the machine).
			independentVal := decodeSingleOp(gen, reducedTape)
			independentRes := eval(independentVal)
			if !preserve(independentRes) {
				return out, fmt.Errorf("independent evaluator did not reproduce reduced counterexample")
			}

			tok := m.EncodeReplayToken(testName, reducedTape)
			decTest, decData, err := ft.DecodeReplayToken(tok)
			if err != nil {
				return out, fmt.Errorf("decode replay token: %w", err)
			}
			if decTest != testName || !slices.Equal(decData, reducedTape) {
				return out, fmt.Errorf("replay token round-trip mismatch: test=%q len=%d", decTest, len(decData))
			}

			var origPath, redPath string
			if corpusDir != "" {
				origPath, err = ftcorpus.Save(corpusDir, buf)
				if err != nil {
					return out, fmt.Errorf("save original corpus tape: %w", err)
				}
				redPath, err = ftcorpus.Save(corpusDir, reducedTape)
				if err != nil {
					return out, fmt.Errorf("save reduced corpus tape: %w", err)
				}
			}

			link := challenge.NewTapeLink(buf, reducedTape, tok, redPath, GeneratorRev, seed)
			reducedRes.Tape = link
			independentRes.Tape = link
			art := BuildTraceArtifact(testName, testName, nil, link, &independentRes)

			out.Found = true
			out.OriginalInput = origVal
			out.ReducedInput = reducedVal
			out.OriginalTape = slices.Clone(buf)
			out.ReducedTape = slices.Clone(reducedTape)
			out.OriginalResult = origRes
			out.ReducedResult = reducedRes
			out.ReplayResult = independentRes
			out.ReplayToken = tok
			out.OriginalCorpus = origPath
			out.ReducedCorpus = redPath
			out.TapeLink = link
			out.Trace = art
			return out, nil
		}
		if lastRes.NonVacuity != nil && lastRes.NonVacuity.SatisfyingCount > 0 {
			satisfying += lastRes.NonVacuity.SatisfyingCount
			if sample == nil && lastRes.NonVacuity.Sample != nil {
				sample = maps.Clone(lastRes.NonVacuity.Sample)
			}
		}
	}

	out.NonVacuity = &challenge.NonVacuityReport{
		SatisfyingCount: satisfying,
		TotalChecked:    attempts,
		Accepted:        satisfying > 0,
		Sample:          sample,
		Reason:          fmt.Sprintf("0 falsifications across %d typed trials (%d satisfied premises)", attempts, satisfying),
	}
	return out, nil
}

// decodeSingleOp decodes the typed input from a single-op machine tape,
// matching Machine.exec's op selection draw before calling gen.
func decodeSingleOp[V any](gen ft.Gen[V], data []byte) V {
	tape := ft.New(data)
	_ = tape.IntN(1)
	return gen(tape)
}

func witnessDetail(r challenge.Result) string {
	if r.Witness != nil && r.Witness.Detail != "" {
		return r.Witness.Detail
	}
	return r.Diagnostics
}

// RefuteLeftCancel searches for a countermodel to left cancellation over finite
// function pairs with sizes in [1, maxSize], shrinks it while preserving
// PremisesHeld && !ConclusionHeld, and replays it independently.
func RefuteLeftCancel(testName string, seed uint64, maxSize, attempts int, requireSurjectiveG bool, corpusDir string) (RefutationOutcome[FiniteFuncPair], error) {
	gen := GenFiniteFuncPair(maxSize)
	eval := func(p FiniteFuncPair) challenge.Result {
		return challenge.CheckLeftCancel(p.F, p.G, requireSurjectiveG)
	}
	preserve := func(r challenge.Result) bool {
		return r.Status == challenge.StatusRefuted &&
			r.FailureClass == challenge.FailureMissingPremise &&
			r.Witness != nil &&
			r.Witness.PremisesHeld &&
			!r.Witness.ConclusionHeld
	}
	return RefuteTyped(testName, seed, attempts, 48, corpusDir, gen, eval, preserve)
}

// RefuteBitVecMidpoint tests midpointNaive against midpointExact under guard
// using typed (uint32, uint32) fuzztape generators.
func RefuteBitVecMidpoint(testName string, seed uint64, attempts int, guard func(uint32, uint32) bool, corpusDir string) (RefutationOutcome[[2]uint32], error) {
	midpointNaive := func(a, b uint32) uint32 { return (a + b) / 2 }
	midpointExact := func(a, b uint32) uint32 { return uint32((uint64(a) + uint64(b)) / 2) }
	gen := GenBitVecPair()
	eval := func(pair [2]uint32) challenge.Result {
		a, b := pair[0], pair[1]
		if guard != nil && !guard(a, b) {
			return challenge.Result{
				Name:   "bitvec_midpoint",
				Status: challenge.StatusPassed,
				NonVacuity: &challenge.NonVacuityReport{
					SatisfyingCount: 0,
					TotalChecked:    1,
					Accepted:        false,
				},
			}
		}
		return challenge.CheckGuardedBitVecLaw(guard, midpointNaive, midpointExact, [][2]uint32{pair})
	}
	preserve := func(r challenge.Result) bool {
		return r.Status == challenge.StatusRefuted &&
			r.FailureClass == challenge.FailureMissingPremise &&
			r.Witness != nil &&
			r.Witness.PremisesHeld &&
			!r.Witness.ConclusionHeld
	}
	return RefuteTyped(testName, seed, attempts, 48, corpusDir, gen, eval, preserve)
}

// RefutePredictive searches for a boolean trace that separates states s1 and s2
// in sys (using direct trace mass comparison so non-distinguishing traces do
// not fall back to BFS during shrinking), shrinks the trace while preserving
// exact disagreement on replay, and verifies independent mass replay.
func RefutePredictive(testName string, seed uint64, sys challenge.PredictiveSystem, s1, s2, maxLen, attempts int, corpusDir string) (RefutationOutcome[[]bool], error) {
	gen := GenBoolTrace(maxLen)
	eval := func(trace []bool) challenge.Result {
		m1, err1 := sys.Mass(s1, trace)
		if err1 != nil {
			return challenge.Result{Name: "predictive_trace", Status: challenge.StatusInconclusive, FailureClass: challenge.FailureEvalError, Diagnostics: err1.Error()}
		}
		m2, err2 := sys.Mass(s2, trace)
		if err2 != nil {
			return challenge.Result{Name: "predictive_trace", Status: challenge.StatusInconclusive, FailureClass: challenge.FailureEvalError, Diagnostics: err2.Error()}
		}
		if m1 != m2 {
			// Delegate to challenge.CheckPredictiveEquivalence on this exact trace.
			return challenge.CheckPredictiveEquivalence(sys, s1, s2, trace)
		}
		return challenge.Result{
			Name:   "predictive_trace",
			Status: challenge.StatusPassed,
			NonVacuity: &challenge.NonVacuityReport{
				SatisfyingCount: 1,
				TotalChecked:    1,
				Accepted:        true,
				Sample:          map[string]string{"trace_len": fmt.Sprintf("%d", len(trace))},
			},
		}
	}
	preserve := func(r challenge.Result) bool {
		return r.Status == challenge.StatusRefuted &&
			r.FailureClass == challenge.FailureDistinguishingSuffix &&
			r.Witness != nil &&
			len(r.Witness.Suffix) > 0 &&
			r.Witness.PremisesHeld &&
			!r.Witness.ConclusionHeld
	}
	return RefuteTyped(testName, seed, attempts, 48, corpusDir, gen, eval, preserve)
}

// RefuteEqualityTable mutates a copy of BinaryDiagramTables with typed
// fuzztape generators and verifies that CheckEqualityLaw detects and shrinks a
// violating table mutation on support -> decode -> first = root.
func RefuteEqualityTable(testName string, seed uint64, attempts int, corpusDir string) (RefutationOutcome[TableMutation], error) {
	base := challenge.BinaryDiagramTables()
	lhsPath := []string{"support", "decode", "first"}
	rhsPath := []string{"root"}
	gen := func(t *ft.Tape) TableMutation {
		name := ft.Pick(t, binaryTableNames)
		tbl := base[name]
		idx := t.IntN(len(tbl))
		cod := binaryTableCodomains[name]
		val := t.IntN(cod)
		return TableMutation{Table: name, Index: idx, Value: val}
	}
	eval := func(mut TableMutation) challenge.Result {
		tables := CloneTables(base)
		tables[mut.Table][mut.Index] = mut.Value
		return challenge.CheckEqualityLaw(tables, lhsPath, rhsPath)
	}
	preserve := func(r challenge.Result) bool {
		return r.Status == challenge.StatusRefuted &&
			r.FailureClass == challenge.FailureInvalidExplanation &&
			r.Witness != nil &&
			r.Witness.PremisesHeld &&
			!r.Witness.ConclusionHeld
	}
	return RefuteTyped(testName, seed, attempts, 32, corpusDir, gen, eval, preserve)
}

// TapeSHA256 returns the lowercase hex SHA-256 digest of data.
func TapeSHA256(data []byte) string {
	sum := sha256.Sum256(data)
	return hex.EncodeToString(sum[:])
}
