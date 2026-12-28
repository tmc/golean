package search

import (
	"cmp"
	"context"
	"fmt"
	"slices"
	"strings"
	"time"
	"unicode"

	"github.com/tmc/golean/exp/internal/axioms"
	"github.com/tmc/golean/exp/proofstate"
	"github.com/tmc/golean/exp/prooftrace"
	"github.com/tmc/golean/exp/synthesis"
)

// Mode selects the candidate ranking strategy used by [Index.Search].
type Mode string

const (
	// ModeName ranks declarations solely by lexical name overlap with the query.
	ModeName Mode = "name"

	// ModeStructural ranks declarations using Loogle-style structural type
	// matching (result head, primary head constant, argument heads, local
	// hypotheses, binder arity, and referenced constants).
	ModeStructural Mode = "structural"
)

// Query specifies a lemma retrieval request against an [Index].
type Query struct {
	GoalTarget      string         `json:"goalTarget,omitempty"`
	GoalExpr        synthesis.Expr `json:"goalExpr,omitempty"`
	Hyps            []string       `json:"hyps,omitempty"`
	HeadConst       string         `json:"headConst,omitempty"`
	RequireConsts   []string       `json:"requireConsts,omitempty"`
	ExcludeNames    []string       `json:"excludeNames,omitempty"`
	ExcludeAxioms   []string       `json:"excludeAxioms,omitempty"`
	ImportedModules []string       `json:"importedModules,omitempty"`
	Mode            Mode           `json:"mode,omitempty"`
	Limit           int            `json:"limit,omitempty"`
}

// Hit is one ranked declaration returned by [Index.Search].
type Hit struct {
	Name          string   `json:"name"`
	Module        string   `json:"module"`
	Kind          string   `json:"kind"`
	Type          string   `json:"type"`
	ResultHead    string   `json:"resultHead,omitempty"`
	HeadConst     string   `json:"headConst,omitempty"`
	ArgHeads      []string `json:"argHeads,omitempty"`
	Score         float64  `json:"score"`
	Matched       []string `json:"matched,omitempty"`
	Axioms        []string `json:"axioms,omitempty"`
	MissingImport bool     `json:"missingImport,omitempty"`
	ImportNote    string   `json:"importNote,omitempty"`
}

// Search ranks declarations in idx matching q. Results are deterministically
// sorted by Score descending, then Name ascending. Excluded targets,
// ExcludeNames, and declarations carrying excluded axioms are filtered out.
func (idx *Index) Search(q Query) []Hit {
	if idx == nil || len(idx.entries) == 0 {
		return nil
	}
	mode := q.Mode
	if mode == "" {
		mode = ModeStructural
	}

	excludedNames := make(map[string]bool, len(q.ExcludeNames))
	for _, n := range q.ExcludeNames {
		if n != "" {
			excludedNames[n] = true
		}
	}
	excludedAxioms := make(map[string]bool, len(q.ExcludeAxioms))
	for _, a := range q.ExcludeAxioms {
		if a != "" {
			excludedAxioms[a] = true
		}
	}

	var importedReach map[string]bool
	if len(q.ImportedModules) > 0 {
		importedReach = idx.reachableModules(q.ImportedModules)
	}

	qShape := queryShape(q)
	hypHeads, hypConsts := parseHyps(q.Hyps)
	queryTokens := tokenizeNameQuery(q)

	hits := make([]Hit, 0, len(idx.entries))
	for _, e := range idx.entries {
		if e.IsTargetExcluded || excludedNames[e.Name] {
			continue
		}
		if hasExcludedAxiom(e.Axioms, excludedAxioms) {
			continue
		}
		if !hasRequiredConsts(e, q.RequireConsts) {
			continue
		}

		var score float64
		var matched []string
		switch mode {
		case ModeName:
			score, matched = scoreName(e, q, queryTokens)
		default:
			score, matched = scoreStructural(e, q, qShape, hypHeads, hypConsts, queryTokens)
		}

		missingImport := false
		importNote := ""
		if importedReach != nil && e.Module != "" && !importedReach[e.Module] {
			missingImport = true
			importNote = fmt.Sprintf("add `import %s` (not imported by current scope)", e.Module)
			matched = append(matched, "missing_import:"+e.Module)
			if score > 0 {
				score -= 0.5
			}
		}

		// Filter out zero-signal hits when the query has substantive criteria,
		// unless RequireConsts explicitly matched.
		hasCriteria := q.GoalTarget != "" || len(q.GoalExpr) > 0 || q.HeadConst != "" || len(q.Hyps) > 0
		if hasCriteria && len(q.RequireConsts) == 0 && score <= 0 {
			continue
		}

		hits = append(hits, Hit{
			Name:          e.Name,
			Module:        e.Module,
			Kind:          e.Kind,
			Type:          e.Type,
			ResultHead:    e.ResultHead,
			HeadConst:     e.HeadConst,
			ArgHeads:      slices.Clone(e.ArgHeads),
			Score:         score,
			Matched:       matched,
			Axioms:        slices.Clone(e.Axioms),
			MissingImport: missingImport,
			ImportNote:    importNote,
		})
	}

	slices.SortFunc(hits, func(a, b Hit) int {
		if a.Score != b.Score {
			if a.Score > b.Score {
				return -1
			}
			return 1
		}
		return cmp.Compare(a.Name, b.Name)
	})
	if q.Limit > 0 && len(hits) > q.Limit {
		hits = hits[:q.Limit]
	}
	return hits
}

func queryShape(q Query) TypeShape {
	var textShape TypeShape
	if q.GoalTarget != "" {
		textShape = ParseTypeShape(q.GoalTarget)
	}
	if len(q.GoalExpr) > 0 {
		exprShape := ParseExprShape(q.GoalExpr)
		if exprShape.ResultHead != "" {
			textShape.ResultHead = exprShape.ResultHead
		}
		if exprShape.HeadConst != "" {
			textShape.HeadConst = exprShape.HeadConst
		}
		if exprShape.Arity > 0 || len(exprShape.ArgHeads) > 0 {
			textShape.Arity = exprShape.Arity
			textShape.ArgHeads = exprShape.ArgHeads
		}
		textShape.TypeConsts = mergeSortedStrings(textShape.TypeConsts, exprShape.TypeConsts)
	}
	return textShape
}

func parseHyps(hyps []string) (heads []string, consts []string) {
	cset := make(map[string]bool)
	for _, h := range hyps {
		body := strings.TrimSpace(h)
		if body == "" {
			continue
		}
		if colon := indexTopLevelByte(body, ':'); colon >= 0 {
			body = strings.TrimSpace(body[colon+1:])
		}
		sh := ParseTypeShape(body)
		if sh.ResultHead != "" {
			heads = append(heads, sh.ResultHead)
		}
		if sh.HeadConst != "" && sh.HeadConst != sh.ResultHead {
			heads = append(heads, sh.HeadConst)
		}
		for _, c := range sh.TypeConsts {
			cset[c] = true
		}
	}
	for c := range cset {
		consts = append(consts, c)
	}
	slices.Sort(consts)
	return heads, consts
}

func hasExcludedAxiom(entryAxioms []string, excluded map[string]bool) bool {
	if len(excluded) == 0 {
		return false
	}
	for _, ax := range entryAxioms {
		if excluded[ax] {
			return true
		}
	}
	return false
}

func hasRequiredConsts(e Entry, required []string) bool {
	for _, req := range required {
		if req == "" {
			continue
		}
		if e.ResultHead == req || e.HeadConst == req || e.Name == req {
			continue
		}
		if slices.Contains(e.TypeConsts, req) || slices.Contains(e.ArgHeads, req) {
			continue
		}
		return false
	}
	return true
}

func scoreName(e Entry, q Query, queryTokens map[string]bool) (float64, []string) {
	var score float64
	var matched []string

	if q.HeadConst != "" {
		if e.Name == q.HeadConst {
			score += 6.0
			matched = append(matched, "name_exact:"+e.Name)
		} else if strings.Contains(strings.ToLower(e.Name), strings.ToLower(q.HeadConst)) {
			score += 3.0
			matched = append(matched, "name_substr:"+q.HeadConst)
		}
	}

	nameTokens := splitTokens(e.Name)
	seen := make(map[string]bool)
	for _, tok := range nameTokens {
		if queryTokens[tok] && !seen[tok] {
			seen[tok] = true
			score += 1.5
			matched = append(matched, "name_token:"+tok)
		}
	}

	if score > 0 && e.Kind == "theorem" {
		score += 0.25
	}
	return score, matched
}

func scoreStructural(e Entry, q Query, qShape TypeShape, hypHeads, hypConsts []string, queryTokens map[string]bool) (float64, []string) {
	var score float64
	var matched []string

	// 1. Conclusion result head match (e.g. Eq, And, BitVec, LE.le).
	if qShape.ResultHead != "" && e.ResultHead == qShape.ResultHead {
		score += 4.0
		matched = append(matched, "result_head:"+e.ResultHead)
	}

	// 2. Primary head constant match (e.g. HAdd.hAdd, HMul.hMul, Nat.add, double).
	targetHead := qShape.HeadConst
	if q.HeadConst != "" {
		targetHead = q.HeadConst
	}
	if targetHead != "" {
		switch {
		case e.HeadConst == targetHead:
			score += 5.0
			matched = append(matched, "head_const:"+e.HeadConst)
		case e.ResultHead == targetHead:
			score += 3.5
			matched = append(matched, "head_result:"+e.ResultHead)
		case slices.Contains(e.TypeConsts, targetHead):
			score += 2.0
			matched = append(matched, "head_in_type:"+targetHead)
		}
	}
	if q.HeadConst != "" && qShape.HeadConst != "" && q.HeadConst != qShape.HeadConst {
		if e.HeadConst == qShape.HeadConst {
			score += 3.0
			matched = append(matched, "goal_head:"+e.HeadConst)
		}
	}

	// 3. Weighted constant overlap across goal, required constants, and local hyps.
	qConsts := make(map[string]bool)
	for _, c := range qShape.TypeConsts {
		qConsts[c] = true
	}
	for _, c := range q.RequireConsts {
		if c != "" {
			qConsts[c] = true
		}
	}
	for _, c := range hypConsts {
		qConsts[c] = true
	}

	unmatchedDomain := 0
	for _, c := range e.TypeConsts {
		if qConsts[c] {
			w := constWeight(c)
			score += w
			if w >= 1.5 {
				matched = append(matched, "const:"+c)
			}
		} else if constWeight(c) >= 1.5 {
			unmatchedDomain++
		}
	}
	if unmatchedDomain > 0 {
		penalty := min(float64(unmatchedDomain)*0.35, 2.0)
		score -= penalty
	}

	// 4. Local hypothesis head matching against declaration argument heads.
	if len(hypHeads) > 0 && len(e.ArgHeads) > 0 {
		remainingArgs := slices.Clone(e.ArgHeads)
		for _, hh := range hypHeads {
			if pos := slices.Index(remainingArgs, hh); pos >= 0 {
				score += 2.5
				matched = append(matched, "hyp_arg:"+hh)
				remainingArgs = slices.Delete(remainingArgs, pos, pos+1)
			}
		}
	}

	// 5. Goal binder argument head overlap (multiset).
	if len(qShape.ArgHeads) > 0 && len(e.ArgHeads) > 0 {
		remainingArgs := slices.Clone(e.ArgHeads)
		argBonus := 0.0
		for _, ah := range qShape.ArgHeads {
			if pos := slices.Index(remainingArgs, ah); pos >= 0 {
				argBonus += 0.75
				matched = append(matched, "arg_head:"+ah)
				remainingArgs = slices.Delete(remainingArgs, pos, pos+1)
				if argBonus >= 3.0 {
					break
				}
			}
		}
		score += argBonus
	}

	// 6. Binder arity alignment.
	if qShape.Arity > 0 || len(q.Hyps) > 0 {
		if e.Arity == qShape.Arity+len(q.Hyps) || e.Arity == qShape.Arity {
			score += 1.0
			matched = append(matched, "arity")
		} else if e.Arity > 0 && absInt(e.Arity-(qShape.Arity+len(q.Hyps))) == 1 {
			score += 0.35
		}
	}

	// 7. Prefer theorems when ranking lemmas for goal closing/rewriting.
	if score > 0 && e.Kind == "theorem" {
		score += 0.5
	}

	// 8. Small lexical tie-breaker.
	for _, tok := range splitTokens(e.Name) {
		if queryTokens[tok] {
			score += 0.15
		}
	}

	return score, matched
}

func constWeight(c string) float64 {
	if strings.HasPrefix(c, "inst") || strings.Contains(c, ".inst") {
		return 0.1
	}
	switch c {
	case "Eq", "Nat", "Int", "Bool", "String", "Prop", "True", "False",
		"OfNat.ofNat", "OfNat", "Add", "Mul", "Sub", "Div", "Mod", "LE", "LT":
		return 0.5
	default:
		return 2.0
	}
}

func tokenizeNameQuery(q Query) map[string]bool {
	tokens := make(map[string]bool)
	add := func(s string) {
		for _, tok := range splitTokens(s) {
			if !nameStopWords[tok] && len(tok) > 1 {
				tokens[tok] = true
			}
		}
	}
	add(q.GoalTarget)
	add(q.HeadConst)
	for _, h := range q.Hyps {
		add(h)
	}
	for _, c := range q.RequireConsts {
		add(c)
	}
	return tokens
}

var nameStopWords = map[string]bool{
	"forall": true, "exists": true, "fun": true, "let": true,
	"in": true, "by": true, "type": true, "prop": true, "sort": true,
}

func splitTokens(s string) []string {
	var out []string
	var seg []rune
	var cur []rune
	flushCur := func() {
		if len(cur) > 0 {
			out = append(out, strings.ToLower(string(cur)))
			cur = cur[:0]
		}
	}
	flushSeg := func() {
		flushCur()
		if len(seg) > 0 {
			full := strings.ToLower(string(seg))
			if len(out) == 0 || out[len(out)-1] != full {
				out = append(out, full)
			}
			seg = seg[:0]
		}
	}
	var prev rune
	for _, r := range s {
		if !unicode.IsLetter(r) && !unicode.IsDigit(r) {
			flushSeg()
			prev = 0
			continue
		}
		if len(cur) > 0 && unicode.IsUpper(r) && unicode.IsLower(prev) {
			flushCur()
		}
		seg = append(seg, r)
		cur = append(cur, r)
		prev = r
	}
	flushSeg()
	return out
}

func absInt(x int) int {
	if x < 0 {
		return -x
	}
	return x
}

// DefaultTacticTemplates returns the default per-candidate tactic templates
// tried by [VerifyCandidates]. It uses "simp only [%s]" rather than bare
// "simp [%s]" so unrelated candidates are not falsely credited for goals
// already closed by Lean's default simp set.
func DefaultTacticTemplates() []string {
	return []string{
		"exact %s",
		"apply %s",
		"rw [%s]",
		"simp only [%s]",
	}
}

// VerifyOptions configures disposable-fork candidate tactic verification.
type VerifyOptions struct {
	TraceID             string
	Module              string
	Header              string
	Statement           string
	ExpectedStatementID string
	Templates           []string
	ExtraTactics        []string
	Budget              proofstate.Budget
	Policy              *axioms.AxiomPolicy
	MaxCandidates       int
	TryAllCandidates    bool
	KeepWinnerHandle    bool
}

// CandidateOutcome summarizes one tactic attempt against a disposable fork.
type CandidateOutcome struct {
	Rank             int                `json:"rank"`
	Candidate        string             `json:"candidate,omitempty"`
	Module           string             `json:"module,omitempty"`
	Tactic           string             `json:"tactic"`
	Outcome          prooftrace.Outcome `json:"outcome"`
	GoalsBefore      int                `json:"goalsBefore"`
	GoalsAfter       int                `json:"goalsAfter"`
	GoalDelta        int                `json:"goalDelta"`
	RemainingGoals   []string           `json:"remainingGoals,omitempty"`
	Verified         bool               `json:"verified"`
	PolicyViolations []string           `json:"policyViolations,omitempty"`
	Heartbeats       uint64             `json:"heartbeats"`
	Elapsed          time.Duration      `json:"elapsed"`
	Error            string             `json:"error,omitempty"`
}

// SearchTraceResult holds the verified outcome, best partial progress, full
// attempt log, and replayable [prooftrace.Trace] from [VerifyCandidates].
type SearchTraceResult struct {
	Verified     bool                       `json:"verified"`
	Winner       *CandidateOutcome          `json:"winner,omitempty"`
	WinnerState  proofstate.StateID         `json:"winnerState,omitempty"`
	BestProgress *CandidateOutcome          `json:"bestProgress,omitempty"`
	Outcomes     []CandidateOutcome         `json:"outcomes"`
	Evidence     *proofstate.ReplayEvidence `json:"evidence,omitempty"`
	Trace        prooftrace.Trace           `json:"trace"`
}

// VerifyCandidates tests ranked hits on disposable forks of st using tactic
// templates (and optional ExtraTactics), ALWAYS releasing non-winning fork
// handles. Every attempt (both successes and failures) is recorded in the
// returned [prooftrace.Trace]. A closing candidate is scored as verified only
// after independent verification via [proofstate.Session.VerifyReplay] passes
// statement-identity, zero-sorry, and [axioms.AxiomPolicy] checks.
func VerifyCandidates(ctx context.Context, sess *proofstate.Session, st proofstate.StateID, hits []Hit, opts VerifyOptions) (SearchTraceResult, error) {
	if sess == nil {
		return SearchTraceResult{}, fmt.Errorf("verify candidates: nil session")
	}
	if st == "" {
		return SearchTraceResult{}, fmt.Errorf("verify candidates: empty state handle")
	}

	baseState, err := sess.Goals(ctx, st)
	if err != nil {
		return SearchTraceResult{}, fmt.Errorf("verify candidates: inspect base state: %w", err)
	}
	goalsBefore := len(baseState.Goals)
	goalTarget := ""
	if goalsBefore > 0 {
		goalTarget = baseState.Goals[0].Target
	}

	stmt := strings.TrimSpace(opts.Statement)
	if stmt == "" {
		stmt = goalTarget
	}

	policy := axioms.CoreAxiomPolicy()
	if opts.Policy != nil {
		policy = *opts.Policy
	}

	templates := opts.Templates
	if len(templates) == 0 {
		templates = DefaultTacticTemplates()
	}

	forkID, err := sess.Fork(ctx, st)
	if err != nil {
		return SearchTraceResult{}, fmt.Errorf("verify candidates: fork base state: %w", err)
	}
	defer func() {
		relCtx, cancel := context.WithTimeout(context.WithoutCancel(ctx), 5*time.Second)
		defer cancel()
		_ = sess.Release(relCtx, forkID)
	}()

	trace := prooftrace.Trace{
		Schema:              prooftrace.Schema,
		ID:                  opts.TraceID,
		Binding:             sess.Binding(),
		Module:              opts.Module,
		Header:              opts.Header,
		Statement:           stmt,
		Goal:                goalTarget,
		ExpectedStatementID: opts.ExpectedStatementID,
		Steps:               []prooftrace.Attempt{},
	}

	res := SearchTraceResult{
		Outcomes: []CandidateOutcome{},
	}

	seq := 0
	var rejectedViolations []string

	tryBatch := func(rank int, candName, candModule string, tactics []string) error {
		if len(tactics) == 0 {
			return nil
		}
		steps, err := sess.TryMany(ctx, forkID, tactics, opts.Budget)
		if err != nil {
			return fmt.Errorf("verify candidates: try batch for %q: %w", candName, err)
		}

		// Collect every disposable child handle created in this batch so none leak.
		childHandles := make([]proofstate.StateID, 0, len(steps))
		for _, step := range steps {
			if step.State != nil && step.State.ID != "" {
				childHandles = append(childHandles, step.State.ID)
			}
		}
		var keptHandle proofstate.StateID
		defer func() {
			toRelease := make([]proofstate.StateID, 0, len(childHandles))
			for _, id := range childHandles {
				if id != "" && id != keptHandle {
					toRelease = append(toRelease, id)
				}
			}
			if len(toRelease) > 0 {
				relCtx, cancel := context.WithTimeout(context.WithoutCancel(ctx), 5*time.Second)
				defer cancel()
				_ = sess.Release(relCtx, toRelease...)
			}
		}()

		for _, step := range steps {
			seq++
			outcome := prooftrace.ClassifyStep(step)
			goalsAfter := goalsBefore
			var remGoals []string
			var childID proofstate.StateID
			complete := false
			hasSorry := false
			if step.State != nil {
				childID = step.State.ID
				goalsAfter = len(step.State.Goals)
				complete = step.State.Complete
				hasSorry = step.State.HasSorry
				if len(step.State.Goals) > 0 {
					remGoals = make([]string, len(step.State.Goals))
					for i, g := range step.State.Goals {
						remGoals[i] = g.Target
					}
				}
			}

			attempt := prooftrace.Attempt{
				Seq:            seq,
				Parent:         st,
				Result:         childID,
				Candidate:      candName,
				Module:         candModule,
				Tactic:         step.Tactic,
				OK:             step.OK,
				Outcome:        outcome,
				Progress:       step.Progress,
				Complete:       complete,
				HasSorry:       hasSorry,
				GoalsBefore:    goalsBefore,
				GoalsAfter:     goalsAfter,
				RemainingGoals: remGoals,
				Heartbeats:     step.Heartbeats,
				ElapsedNS:      step.Elapsed.Nanoseconds(),
				BudgetExceeded: step.BudgetExceeded,
				Error:          step.Error,
			}

			co := CandidateOutcome{
				Rank:           rank,
				Candidate:      candName,
				Module:         candModule,
				Tactic:         step.Tactic,
				Outcome:        outcome,
				GoalsBefore:    goalsBefore,
				GoalsAfter:     goalsAfter,
				GoalDelta:      goalsBefore - goalsAfter,
				RemainingGoals: slices.Clone(remGoals),
				Heartbeats:     step.Heartbeats,
				Elapsed:        step.Elapsed,
				Error:          step.Error,
			}

			if outcome == prooftrace.OutcomeProgress {
				if res.BestProgress == nil || co.GoalsAfter < res.BestProgress.GoalsAfter {
					cp := co
					res.BestProgress = &cp
				}
			}

			if outcome == prooftrace.OutcomeClosed && childID != "" && !res.Verified {
				ev, verr := sess.VerifyReplay(ctx, childID, policy)
				violations, checkErr := prooftrace.CheckEvidence(ev, opts.ExpectedStatementID, policy)
				if len(violations) > 0 {
					co.PolicyViolations = slices.Clone(violations)
					rejectedViolations = append(rejectedViolations, violations...)
				}
				if verr == nil && checkErr == nil && ev.Verified {
					script, serr := sess.Script(childID)
					if serr != nil {
						return fmt.Errorf("verify candidates: reconstruct script for %q: %w", candName, serr)
					}
					co.Verified = true
					cp := co
					evCopy := ev
					res.Verified = true
					res.Winner = &cp
					res.Evidence = &evCopy
					trace.FinalScript = script
					trace.Evidence = &evCopy
					trace.ScoreVerified = true
					trace.PolicyViolations = nil
					if trace.ExpectedStatementID == "" && ev.StatementID != "" {
						trace.ExpectedStatementID = ev.StatementID
					}
					if opts.KeepWinnerHandle {
						keptHandle = childID
						res.WinnerState = childID
					}
				} else {
					rejectErr := verr
					if rejectErr == nil {
						rejectErr = checkErr
					}
					if rejectErr != nil {
						co.Error = rejectErr.Error()
						attempt.Error = rejectErr.Error()
						trace.Notes = append(trace.Notes, fmt.Sprintf("candidate %q (%s) closed goal provisionally but failed independent verification: %v", candName, step.Tactic, rejectErr))
					}
				}
			}

			trace.Steps = append(trace.Steps, attempt)
			res.Outcomes = append(res.Outcomes, co)

			if res.Verified && !opts.TryAllCandidates {
				break
			}
		}
		return nil
	}

	limit := len(hits)
	if opts.MaxCandidates > 0 && opts.MaxCandidates < limit {
		limit = opts.MaxCandidates
	}

	for i := 0; i < limit; i++ {
		hit := hits[i]
		if hit.MissingImport && hit.ImportNote != "" {
			trace.Notes = append(trace.Notes, fmt.Sprintf("candidate %q requires import: %s", hit.Name, hit.ImportNote))
		}
		tactics := make([]string, 0, len(templates))
		for _, tmpl := range templates {
			if strings.Contains(tmpl, "%s") {
				tactics = append(tactics, fmt.Sprintf(tmpl, hit.Name))
			} else {
				tactics = append(tactics, tmpl)
			}
		}
		if err := tryBatch(i+1, hit.Name, hit.Module, tactics); err != nil {
			return SearchTraceResult{}, err
		}
		if res.Verified && !opts.TryAllCandidates {
			break
		}
	}

	if (!res.Verified || opts.TryAllCandidates) && len(opts.ExtraTactics) > 0 {
		if err := tryBatch(0, "", "", opts.ExtraTactics); err != nil {
			return SearchTraceResult{}, err
		}
	}

	if !res.Verified && len(rejectedViolations) > 0 {
		slices.Sort(rejectedViolations)
		trace.PolicyViolations = slices.Compact(rejectedViolations)
	}

	res.Trace = trace
	return res, nil
}

// EvalCase is one retrieval benchmark case for [EvaluateTopK].
type EvalCase struct {
	ID        string
	Query     Query
	Expected  []string
	Header    string
	Statement string
}

// TopKMetrics reports retrieval hit counts and rates at Top-1, Top-5, and Top-10.
type TopKMetrics struct {
	Total     int     `json:"total"`
	Top1      int     `json:"top1"`
	Top5      int     `json:"top5"`
	Top10     int     `json:"top10"`
	Top1Rate  float64 `json:"top1Rate"`
	Top5Rate  float64 `json:"top5Rate"`
	Top10Rate float64 `json:"top10Rate"`
}

func (m *TopKMetrics) record(rank int) {
	m.Total++
	if rank > 0 {
		if rank <= 1 {
			m.Top1++
		}
		if rank <= 5 {
			m.Top5++
		}
		if rank <= 10 {
			m.Top10++
		}
	}
	if m.Total > 0 {
		m.Top1Rate = float64(m.Top1) / float64(m.Total)
		m.Top5Rate = float64(m.Top5) / float64(m.Total)
		m.Top10Rate = float64(m.Top10) / float64(m.Total)
	}
}

// EvalCaseResult reports per-case 1-based rank across retrieval modes.
// A rank of 0 indicates no expected candidate appeared within the evaluated window.
type EvalCaseResult struct {
	ID               string `json:"id"`
	NameRank         int    `json:"nameRank"`
	StructuralRank   int    `json:"structuralRank"`
	VerifiedRank     int    `json:"verifiedRank"`
	VerifiedClosed   bool   `json:"verifiedClosed"`
	VerifiedProgress bool   `json:"verifiedProgress"`
}

// TopKReport compares [ModeName], [ModeStructural], and fork-verified
// applicability at Top-1, Top-5, and Top-10.
type TopKReport struct {
	Name         TopKMetrics      `json:"name"`
	Structural   TopKMetrics      `json:"structural"`
	ForkVerified TopKMetrics      `json:"forkVerified"`
	Cases        []EvalCaseResult `json:"cases"`
}

// EvaluateTopK evaluates [ModeName], [ModeStructural], and (when sess is
// non-nil) disposable-fork verified retrieval at Top-1, Top-5, and Top-10.
func EvaluateTopK(ctx context.Context, idx *Index, sess *proofstate.Session, cases []EvalCase, opts VerifyOptions) (TopKReport, error) {
	if idx == nil {
		return TopKReport{}, fmt.Errorf("evaluate top-k: nil index")
	}
	report := TopKReport{
		Cases: make([]EvalCaseResult, 0, len(cases)),
	}

	for _, c := range cases {
		limit := max(c.Query.Limit, 10)

		nameQ := c.Query
		nameQ.Mode = ModeName
		nameQ.Limit = limit
		nameHits := idx.Search(nameQ)
		nameRank := firstExpectedRank(nameHits, c.Expected)
		report.Name.record(nameRank)

		structQ := c.Query
		structQ.Mode = ModeStructural
		structQ.Limit = limit
		structHits := idx.Search(structQ)
		structRank := firstExpectedRank(structHits, c.Expected)
		report.Structural.record(structRank)

		cr := EvalCaseResult{
			ID:             c.ID,
			NameRank:       nameRank,
			StructuralRank: structRank,
		}

		stmt := strings.TrimSpace(c.Statement)
		if stmt == "" {
			stmt = strings.TrimSpace(c.Query.GoalTarget)
		}
		if sess != nil && stmt != "" {
			st, err := sess.StartTheorem(ctx, c.Header, stmt)
			if err != nil {
				return TopKReport{}, fmt.Errorf("evaluate top-k case %q: start goal: %w", c.ID, err)
			}
			caseOpts := opts
			caseOpts.TraceID = c.ID
			caseOpts.Header = c.Header
			caseOpts.Statement = stmt
			caseOpts.KeepWinnerHandle = false
			if caseOpts.MaxCandidates <= 0 {
				caseOpts.MaxCandidates = min(len(structHits), 10)
			}

			vres, verr := VerifyCandidates(ctx, sess, st.ID, structHits, caseOpts)
			relCtx, cancel := context.WithTimeout(context.WithoutCancel(ctx), 5*time.Second)
			_ = sess.Release(relCtx, st.ID)
			cancel()
			if verr != nil {
				return TopKReport{}, fmt.Errorf("evaluate top-k case %q: %w", c.ID, verr)
			}

			ranked := rerankByVerification(structHits, vres.Outcomes)
			cr.VerifiedRank = firstExpectedRank(ranked, c.Expected)
			cr.VerifiedClosed = vres.Verified
			cr.VerifiedProgress = vres.BestProgress != nil
			report.ForkVerified.record(cr.VerifiedRank)
		}

		report.Cases = append(report.Cases, cr)
	}

	return report, nil
}

func firstExpectedRank(hits []Hit, expected []string) int {
	for i, h := range hits {
		if slices.Contains(expected, h.Name) {
			return i + 1
		}
	}
	return 0
}

func rerankByVerification(hits []Hit, outcomes []CandidateOutcome) []Hit {
	type candStatus struct {
		verifiedClosed bool
		progress       bool
		bestGoalsAfter int
	}
	status := make(map[string]candStatus, len(hits))
	for _, o := range outcomes {
		if o.Candidate == "" {
			continue
		}
		cur := status[o.Candidate]
		if o.Verified && o.Outcome == prooftrace.OutcomeClosed {
			cur.verifiedClosed = true
		}
		if o.Outcome == prooftrace.OutcomeProgress {
			if !cur.progress || o.GoalsAfter < cur.bestGoalsAfter {
				cur.progress = true
				cur.bestGoalsAfter = o.GoalsAfter
			}
		}
		status[o.Candidate] = cur
	}

	type indexedHit struct {
		orig int
		hit  Hit
		st   candStatus
	}
	items := make([]indexedHit, len(hits))
	for i, h := range hits {
		items[i] = indexedHit{orig: i, hit: h, st: status[h.Name]}
	}
	slices.SortStableFunc(items, func(a, b indexedHit) int {
		if a.st.verifiedClosed != b.st.verifiedClosed {
			if a.st.verifiedClosed {
				return -1
			}
			return 1
		}
		if a.st.progress != b.st.progress {
			if a.st.progress {
				return -1
			}
			return 1
		}
		if a.st.progress && b.st.progress && a.st.bestGoalsAfter != b.st.bestGoalsAfter {
			return cmp.Compare(a.st.bestGoalsAfter, b.st.bestGoalsAfter)
		}
		return cmp.Compare(a.orig, b.orig)
	})

	out := make([]Hit, len(items))
	for i, it := range items {
		out[i] = it.hit
	}
	return out
}
