//go:build darwin || linux

package batchinspect

import (
	"context"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"reflect"
	"slices"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/tmc/golean/environment"
	"github.com/tmc/golean/toolchain"
)

type artifactStats struct {
	files int
	bytes int64
}

func measureBuildInputs(root string) (artifactStats, error) {
	realRoot, err := filepath.EvalSymlinks(root)
	if err != nil {
		return artifactStats{}, err
	}
	var st artifactStats
	err = filepath.WalkDir(realRoot, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		name := d.Name()
		if d.IsDir() {
			if name == ".git" {
				return filepath.SkipDir
			}
			return nil
		}
		switch {
		case name == "lean-toolchain", name == "lakefile.toml", name == "lakefile.lean", name == "lake-manifest.json":
		case strings.HasSuffix(name, ".olean"), strings.HasSuffix(name, ".olean.private"), strings.HasSuffix(name, ".olean.server"), strings.HasSuffix(name, ".ir"):
		default:
			return nil
		}
		info, err := d.Info()
		if err != nil {
			return err
		}
		st.files++
		st.bytes += info.Size()
		return nil
	})
	return st, err
}

func toolchainLeanLibDir(tc toolchain.Toolchain) (string, error) {
	if tc.Root != "" {
		cand := filepath.Join(tc.Root, "lib", "lean")
		if info, err := os.Stat(cand); err == nil && info.IsDir() {
			return cand, nil
		}
	}
	home, err := os.UserHomeDir()
	if err != nil {
		return "", err
	}
	cand := filepath.Join(home, ".elan", "toolchains", "leanprover--lean4---"+testRelease(), "lib", "lean")
	if info, err := os.Stat(cand); err == nil && info.IsDir() {
		return cand, nil
	}
	return "", fmt.Errorf("cannot locate Lean %s lib/lean directory", testRelease())
}

func makePrivateCacheDir(tb testing.TB, name string) string {
	tb.Helper()
	realTmp, err := filepath.EvalSymlinks(tb.TempDir())
	if err != nil {
		tb.Fatalf("EvalSymlinks(TempDir): %v", err)
	}
	dir := filepath.Join(realTmp, name)
	if err := os.MkdirAll(dir, 0700); err != nil {
		tb.Fatalf("mkdir cache %s: %v", dir, err)
	}
	return dir
}

func scaleProjectWithToolchainLib(tb testing.TB, dir string, tc toolchain.Toolchain, pkgName, libSubdir string) artifactStats {
	tb.Helper()
	libRoot, err := toolchainLeanLibDir(tc)
	if err != nil {
		tb.Fatalf("locate toolchain lib: %v", err)
	}
	src := filepath.Join(libRoot, libSubdir)
	if _, err := os.Stat(src); err != nil {
		tb.Fatalf("toolchain lib %s not found: %v", src, err)
	}
	dst := filepath.Join(dir, ".lake", "packages", pkgName, ".lake", "build", "lib", "lean", libSubdir)
	if err := cloneDir(src, dst); err != nil {
		tb.Fatalf("clone %s -> %s: %v", src, dst, err)
	}
	st, err := measureBuildInputs(dir)
	if err != nil {
		tb.Fatalf("measureBuildInputs: %v", err)
	}
	return st
}

type trialStats struct {
	samples      []time.Duration
	digestPasses int
	workerSpawns int
}

func (s trialStats) medianMS() float64 {
	if len(s.samples) == 0 {
		return 0
	}
	cp := slices.Clone(s.samples)
	slices.Sort(cp)
	n := len(cp)
	if n%2 == 1 {
		return float64(cp[n/2]) / float64(time.Millisecond)
	}
	return float64(cp[n/2-1]+cp[n/2]) / (2 * float64(time.Millisecond))
}

func (s trialStats) minMS() float64 {
	if len(s.samples) == 0 {
		return 0
	}
	m := s.samples[0]
	for _, d := range s.samples[1:] {
		if d < m {
			m = d
		}
	}
	return float64(m) / float64(time.Millisecond)
}

func (s trialStats) maxMS() float64 {
	if len(s.samples) == 0 {
		return 0
	}
	m := s.samples[0]
	for _, d := range s.samples[1:] {
		if d > m {
			m = d
		}
	}
	return float64(m) / float64(time.Millisecond)
}

type workloadBOutput struct {
	inspections map[string][]environment.Inspection
	lookups     map[string]*environment.Declaration
}

func envIntOrDefault(key string, def int) int {
	if v := os.Getenv(key); v != "" {
		if n, err := strconv.Atoi(v); err == nil && n > 0 {
			return n
		}
	}
	return def
}

type benchMode struct {
	name string
	run  func(ctx context.Context) (digests int, spawns int, err error)
}

// runInterleaved executes modes in rotated order across trials to balance host
// jitter across modes. If discardWarmup is true, one extra leading round is
// executed and excluded from retained samples.
func runInterleaved(t *testing.T, ctx context.Context, phase string, modes []benchMode, trials int, discardWarmup bool, freshCachePerRun bool, sharedCache string) map[string]*trialStats {
	t.Helper()
	results := make(map[string]*trialStats, len(modes))
	for _, m := range modes {
		results[m.name] = &trialStats{}
	}

	totalRounds := trials
	if discardWarmup {
		totalRounds++
	}
	for round := range totalRounds {
		isWarmup := discardWarmup && round == 0
		for offset := range len(modes) {
			m := modes[(round+offset)%len(modes)]
			if freshCachePerRun {
				cacheDir := makePrivateCacheDir(t, fmt.Sprintf("cold-%s-%d-%d", phase, round, offset))
				t.Setenv("GOLEAN_QUERY_CACHE", cacheDir)
			} else {
				t.Setenv("GOLEAN_QUERY_CACHE", sharedCache)
			}
			start := time.Now()
			digests, spawns, err := m.run(ctx)
			elapsed := time.Since(start)
			if err != nil {
				t.Fatalf("%s round %d mode %s: %v", phase, round, m.name, err)
			}
			if !isWarmup {
				st := results[m.name]
				st.samples = append(st.samples, elapsed)
				st.digestPasses = digests
				st.workerSpawns = spawns
			}
		}
	}
	return results
}

func formatBenchTable(title string, art artifactStats, digestMS float64, phase string, order []string, stats map[string]*trialStats, baselineOneShot, baselineSession string) string {
	var b strings.Builder
	mib := float64(art.bytes) / (1024 * 1024)
	fmt.Fprintf(&b, "\n=== %s [%s] | inputs: %d files, %.1f MiB | 1x BuildDigest: %.1f ms ===\n",
		title, phase, art.files, mib, digestMS)
	fmt.Fprintf(&b, "| %-34s | %6s | %10s | %10s | %10s | %10s | %12s | %7s | %6s |\n",
		"Mode", "Trials", "Median(ms)", "Min(ms)", "Max(ms)", "vs 1-shot", "vs OpenSess", "Digests", "Spawns")
	fmt.Fprintf(&b, "|%s|%s|%s|%s|%s|%s|%s|%s|%s|\n",
		strings.Repeat("-", 36), strings.Repeat("-", 8), strings.Repeat("-", 12),
		strings.Repeat("-", 12), strings.Repeat("-", 12), strings.Repeat("-", 12),
		strings.Repeat("-", 14), strings.Repeat("-", 9), strings.Repeat("-", 8))

	oneShotMed := stats[baselineOneShot].medianMS()
	sessMed := stats[baselineSession].medianMS()
	for _, name := range order {
		st := stats[name]
		med := st.medianMS()
		vsOne := "-"
		if oneShotMed > 0 && med > 0 {
			vsOne = fmt.Sprintf("%.2fx", oneShotMed/med)
		}
		vsSess := "-"
		if sessMed > 0 && med > 0 {
			vsSess = fmt.Sprintf("%.2fx", sessMed/med)
		}
		fmt.Fprintf(&b, "| %-34s | %6d | %10.1f | %10.1f | %10.1f | %10s | %12s | %7d | %6d |\n",
			name, len(st.samples), med, st.minMS(), st.maxMS(), vsOne, vsSess, st.digestPasses, st.workerSpawns)
	}
	return b.String()
}

// TestBatchBench runs matched cold vs warm repeated interleaved benchmarks
// comparing:
//  1. One-shot compiled environment queries
//  2. Single-call environment.Summarize batching (Workload A)
//  3. environment.OpenSession repeated calls
//  4. batchinspect ModeImmutable (cold, warm 1st batch, warm 2nd batch on open session)
//
// across both Std-scale (~2,012 files, ~330 MiB) and Lean/provenance.md-scale
// (~5,204 files, ~1,420 MiB) APFS-cloned artifact trees.
//
// Gated on GOLEAN_BENCH_BATCH=1 so default `go test ./...` stays fast.
func TestBatchBench(t *testing.T) {
	if os.Getenv("GOLEAN_BENCH_BATCH") != "1" {
		t.Skip("set GOLEAN_BENCH_BATCH=1 to run batchinspect benchmarks")
	}
	ctx := t.Context()

	warmTrials := envIntOrDefault("GOLEAN_BENCH_WARM_TRIALS", 3)
	coldTrials := envIntOrDefault("GOLEAN_BENCH_COLD_TRIALS", 1)
	discardWarmup := os.Getenv("GOLEAN_BENCH_DISCARD_WARMUP") == "1"

	tiers := []struct {
		name      string
		pkgName   string
		libSubdir string
	}{
		{name: "Std", pkgName: "std", libSubdir: "Std"},
		{name: "Lean", pkgName: "lean", libSubdir: "Lean"},
	}

	for _, tier := range tiers {
		t.Run(tier.name, func(t *testing.T) {
			fix := cloneSyntheticProject(t)
			art := scaleProjectWithToolchainLib(t, fix.dir, fix.tc, tier.pkgName, tier.libSubdir)

			// Measure single BuildDigest pass latency (1 warmup + 3 samples).
			var digestSamples []time.Duration
			var wantDigest [32]byte
			for i := range 4 {
				start := time.Now()
				d, err := BuildDigest(ctx, fix.dir)
				elapsed := time.Since(start)
				if err != nil {
					t.Fatalf("BuildDigest: %v", err)
				}
				if i == 0 {
					wantDigest = d
				} else {
					if d != wantDigest {
						t.Fatalf("BuildDigest changed unexpectedly during benchmark setup")
					}
					digestSamples = append(digestSamples, elapsed)
				}
			}
			digestMS := (trialStats{samples: digestSamples}).medianMS()
			wantBuildHex := fmt.Sprintf("%x", wantDigest)

			// Pre-populate a shared warm query cache dir for the warm phase.
			warmCache := makePrivateCacheDir(t, "warm-cache")
			t.Setenv("GOLEAN_QUERY_CACHE", warmCache)
			if _, err := cachedQuery(ctx, fix.tc, t.TempDir()); err != nil {
				t.Fatalf("pre-populate compiled query cache: %v", err)
			}

			// Collect clean environment references using OpenSession to avoid
			// redundant setup spawns while still priming the warm cache and
			// verifying exact BuildSHA256 parity.
			refSess, err := environment.OpenSession(ctx, fix.tc, fix.dir)
			if err != nil {
				t.Fatalf("reference environment.OpenSession: %v", err)
			}
			refSummaries, err := refSess.Summarize(ctx, "Bench.Api", fix.apiDecls...)
			if err != nil {
				refSess.Close()
				t.Fatalf("reference Summarize: %v", err)
			}
			if len(refSummaries) != len(fix.apiDecls) {
				refSess.Close()
				t.Fatalf("reference summaries len = %d, want %d", len(refSummaries), len(fix.apiDecls))
			}
			for _, row := range refSummaries {
				if row.Provenance.BuildSHA256 != wantBuildHex {
					refSess.Close()
					t.Fatalf("reference BuildSHA256 = %s, want %s", row.Provenance.BuildSHA256, wantBuildHex)
				}
			}

			modDecls := map[string][]string{
				"Bench.Core":  fix.coreDecls,
				"Bench.Props": fix.propsDecls,
				"Bench.Api":   fix.apiDecls,
			}
			refB := workloadBOutput{
				inspections: make(map[string][]environment.Inspection, len(fix.modules)),
				lookups:     make(map[string]*environment.Declaration, len(fix.modules)),
			}
			for _, mod := range fix.modules {
				insps, err := refSess.Inspect(ctx, mod, modDecls[mod]...)
				if err != nil {
					refSess.Close()
					t.Fatalf("reference Inspect(%s): %v", mod, err)
				}
				decl, err := refSess.Lookup(ctx, mod, modDecls[mod][0])
				if err != nil {
					refSess.Close()
					t.Fatalf("reference Lookup(%s): %v", mod, err)
				}
				refB.inspections[mod] = insps
				refB.lookups[mod] = decl
			}
			refSess.Close()

			// ================================================================
			// Workload A: Single module Bench.Api, N = 8 declarations
			// ================================================================
			reqsA := make([]Request, len(fix.apiDecls))
			for i, name := range fix.apiDecls {
				reqsA[i] = Request{Kind: KindSummary, Module: "Bench.Api", Names: []string{name}}
			}

			verifyWorkloadA := func(got []environment.Summary) error {
				if !reflect.DeepEqual(got, refSummaries) {
					return fmt.Errorf("Workload A payload mismatch vs clean environment reference")
				}
				for _, row := range got {
					if row.Provenance.BuildSHA256 != wantBuildHex {
						return fmt.Errorf("Workload A BuildSHA256 = %s, want %s", row.Provenance.BuildSHA256, wantBuildHex)
					}
				}
				return nil
			}

			modeAOneShot := benchMode{
				name: "1. one-shot Summarize x8",
				run: func(ctx context.Context) (int, int, error) {
					got := make([]environment.Summary, 0, len(fix.apiDecls))
					for _, name := range fix.apiDecls {
						rows, err := environment.Summarize(ctx, fix.dir, "Bench.Api", name)
						if err != nil {
							return 0, 0, err
						}
						got = append(got, rows...)
					}
					return 2 * len(fix.apiDecls), len(fix.apiDecls), verifyWorkloadA(got)
				},
			}
			modeASummarizeBatch := benchMode{
				name: "2. environment.Summarize(8 names)",
				run: func(ctx context.Context) (int, int, error) {
					got, err := environment.Summarize(ctx, fix.dir, "Bench.Api", fix.apiDecls...)
					if err != nil {
						return 0, 0, err
					}
					return 2, 1, verifyWorkloadA(got)
				},
			}
			modeAOpenSession := benchMode{
				name: "3. environment.OpenSession x8",
				run: func(ctx context.Context) (int, int, error) {
					es, err := environment.OpenSession(ctx, fix.tc, fix.dir)
					if err != nil {
						return 0, 0, err
					}
					defer es.Close()
					got := make([]environment.Summary, 0, len(fix.apiDecls))
					for _, name := range fix.apiDecls {
						rows, err := es.Summarize(ctx, "Bench.Api", name)
						if err != nil {
							return 0, 0, err
						}
						got = append(got, rows...)
					}
					return 1 + 2*len(fix.apiDecls), 1, verifyWorkloadA(got)
				},
			}
			modeABatchFresh := benchMode{
				name: "4. batchinspect ModeImmutable",
				run: func(ctx context.Context) (int, int, error) {
					s, err := Open(ctx, fix.dir, Options{Mode: ModeImmutable, Toolchain: &fix.tc})
					if err != nil {
						return 0, 0, err
					}
					defer s.Close()
					res, err := s.RunBatch(ctx, reqsA)
					if err != nil {
						return 0, 0, err
					}
					got := make([]environment.Summary, 0, len(res))
					for _, r := range res {
						got = append(got, r.Summaries...)
					}
					st := s.Stats()
					return st.DigestPasses, st.WorkerSpawns, verifyWorkloadA(got)
				},
			}

			// Workload A Cold (fresh private GOLEAN_QUERY_CACHE dir per run).
			coldModesA := []benchMode{modeAOneShot, modeASummarizeBatch, modeAOpenSession, modeABatchFresh}
			coldOrderA := []string{modeAOneShot.name, modeASummarizeBatch.name, modeAOpenSession.name, modeABatchFresh.name}
			coldStatsA := runInterleaved(t, ctx, tier.name+"-A-cold", coldModesA, coldTrials, false, true, "")
			t.Log(formatBenchTable(
				fmt.Sprintf("Workload A (%s: Bench.Api, N=8 decls)", tier.name),
				art, digestMS, "COLD (fresh GOLEAN_QUERY_CACHE)",
				coldOrderA, coldStatsA, modeAOneShot.name, modeAOpenSession.name,
			))

			// Workload A Warm (pre-populated cache + warm page cache + 2nd batch on open session).
			t.Setenv("GOLEAN_QUERY_CACHE", warmCache)
			warmSessA, err := Open(ctx, fix.dir, Options{Mode: ModeImmutable, Toolchain: &fix.tc})
			if err != nil {
				t.Fatalf("open warm batchinspect session A: %v", err)
			}
			defer warmSessA.Close()
			if _, err := warmSessA.RunBatch(ctx, reqsA); err != nil {
				t.Fatalf("prime warm batchinspect session A: %v", err)
			}
			modeABatchWarm2nd := benchMode{
				name: "5. batchinspect (warm open sess)",
				run: func(ctx context.Context) (int, int, error) {
					before := warmSessA.Stats()
					res, err := warmSessA.RunBatch(ctx, reqsA)
					if err != nil {
						return 0, 0, err
					}
					got := make([]environment.Summary, 0, len(res))
					for _, r := range res {
						got = append(got, r.Summaries...)
					}
					after := warmSessA.Stats()
					return after.DigestPasses - before.DigestPasses, after.WorkerSpawns - before.WorkerSpawns, verifyWorkloadA(got)
				},
			}

			warmModesA := []benchMode{modeAOneShot, modeASummarizeBatch, modeAOpenSession, modeABatchFresh, modeABatchWarm2nd}
			warmOrderA := []string{modeAOneShot.name, modeASummarizeBatch.name, modeAOpenSession.name, modeABatchFresh.name, modeABatchWarm2nd.name}
			warmStatsA := runInterleaved(t, ctx, tier.name+"-A-warm", warmModesA, warmTrials, discardWarmup, false, warmCache)
			t.Log(formatBenchTable(
				fmt.Sprintf("Workload A (%s: Bench.Api, N=8 decls)", tier.name),
				art, digestMS, "WARM (pre-populated cache + warm page cache)",
				warmOrderA, warmStatsA, modeAOneShot.name, modeAOpenSession.name,
			))

			// ================================================================
			// Workload B: Multi-module Inspect + Lookup across 3 modules
			// (leandiff/leanvet shape: 3 modules x [Inspect(8) + Lookup(1)] = 6 ops)
			// ================================================================
			verifyWorkloadB := func(got workloadBOutput) error {
				if !reflect.DeepEqual(got.inspections, refB.inspections) {
					return fmt.Errorf("Workload B inspections mismatch vs clean environment reference")
				}
				if !reflect.DeepEqual(got.lookups, refB.lookups) {
					return fmt.Errorf("Workload B lookups mismatch vs clean environment reference")
				}
				for _, mod := range fix.modules {
					if got.lookups[mod].Provenance.BuildSHA256 != wantBuildHex {
						return fmt.Errorf("Workload B %s BuildSHA256 mismatch", mod)
					}
				}
				return nil
			}

			modeBOneShot := benchMode{
				name: "1. one-shot Inspect+Lookup (3 mod)",
				run: func(ctx context.Context) (int, int, error) {
					out := workloadBOutput{
						inspections: make(map[string][]environment.Inspection, len(fix.modules)),
						lookups:     make(map[string]*environment.Declaration, len(fix.modules)),
					}
					for _, mod := range fix.modules {
						insps, err := environment.Inspect(ctx, fix.dir, mod, modDecls[mod]...)
						if err != nil {
							return 0, 0, err
						}
						decl, err := environment.Lookup(ctx, fix.dir, mod, modDecls[mod][0])
						if err != nil {
							return 0, 0, err
						}
						out.inspections[mod] = insps
						out.lookups[mod] = decl
					}
					return 2 * 2 * len(fix.modules), 2 * len(fix.modules), verifyWorkloadB(out)
				},
			}
			modeBOpenSession := benchMode{
				name: "2. environment.OpenSession (3 mod)",
				run: func(ctx context.Context) (int, int, error) {
					es, err := environment.OpenSession(ctx, fix.tc, fix.dir)
					if err != nil {
						return 0, 0, err
					}
					defer es.Close()
					out := workloadBOutput{
						inspections: make(map[string][]environment.Inspection, len(fix.modules)),
						lookups:     make(map[string]*environment.Declaration, len(fix.modules)),
					}
					for _, mod := range fix.modules {
						insps, err := es.Inspect(ctx, mod, modDecls[mod]...)
						if err != nil {
							return 0, 0, err
						}
						decl, err := es.Lookup(ctx, mod, modDecls[mod][0])
						if err != nil {
							return 0, 0, err
						}
						out.inspections[mod] = insps
						out.lookups[mod] = decl
					}
					return 1 + 2*2*len(fix.modules), len(fix.modules), verifyWorkloadB(out)
				},
			}
			runDoB := func(ctx context.Context, s *Session) (workloadBOutput, error) {
				inspRefs := make(map[string]InspectRef, len(fix.modules))
				declRefs := make(map[string]DeclRef, len(fix.modules))
				br, err := s.Do(ctx, func(tx *Tx) error {
					for _, mod := range fix.modules {
						ir, err := tx.Inspect(ctx, mod, modDecls[mod]...)
						if err != nil {
							return err
						}
						dr, err := tx.Lookup(ctx, mod, modDecls[mod][0])
						if err != nil {
							return err
						}
						inspRefs[mod] = ir
						declRefs[mod] = dr
					}
					return nil
				})
				if err != nil {
					return workloadBOutput{}, err
				}
				out := workloadBOutput{
					inspections: make(map[string][]environment.Inspection, len(fix.modules)),
					lookups:     make(map[string]*environment.Declaration, len(fix.modules)),
				}
				for _, mod := range fix.modules {
					insps, err := br.Inspect(inspRefs[mod])
					if err != nil {
						return workloadBOutput{}, err
					}
					decl, err := br.Decl(declRefs[mod])
					if err != nil {
						return workloadBOutput{}, err
					}
					out.inspections[mod] = insps
					out.lookups[mod] = decl
				}
				return out, nil
			}
			modeBBatchDo := benchMode{
				name: "3. batchinspect Do/Tx (3 mod)",
				run: func(ctx context.Context) (int, int, error) {
					s, err := Open(ctx, fix.dir, Options{Mode: ModeImmutable, Toolchain: &fix.tc})
					if err != nil {
						return 0, 0, err
					}
					defer s.Close()
					out, err := runDoB(ctx, s)
					if err != nil {
						return 0, 0, err
					}
					st := s.Stats()
					return st.DigestPasses, st.WorkerSpawns, verifyWorkloadB(out)
				},
			}

			// Workload B Cold.
			coldModesB := []benchMode{modeBOneShot, modeBOpenSession, modeBBatchDo}
			coldOrderB := []string{modeBOneShot.name, modeBOpenSession.name, modeBBatchDo.name}
			coldStatsB := runInterleaved(t, ctx, tier.name+"-B-cold", coldModesB, coldTrials, false, true, "")
			t.Log(formatBenchTable(
				fmt.Sprintf("Workload B (%s: 3 modules Inspect+Lookup, 6 ops)", tier.name),
				art, digestMS, "COLD (fresh GOLEAN_QUERY_CACHE)",
				coldOrderB, coldStatsB, modeBOneShot.name, modeBOpenSession.name,
			))

			// Workload B Warm (pre-populated cache + warm page cache).
			warmModesB := []benchMode{modeBOneShot, modeBOpenSession, modeBBatchDo}
			warmOrderB := []string{modeBOneShot.name, modeBOpenSession.name, modeBBatchDo.name}
			warmStatsB := runInterleaved(t, ctx, tier.name+"-B-warm", warmModesB, warmTrials, discardWarmup, false, warmCache)
			t.Log(formatBenchTable(
				fmt.Sprintf("Workload B (%s: 3 modules Inspect+Lookup, 6 ops)", tier.name),
				art, digestMS, "WARM (pre-populated cache + warm page cache)",
				warmOrderB, warmStatsB, modeBOneShot.name, modeBOpenSession.name,
			))
		})
	}
}
