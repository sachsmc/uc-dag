# Implementation Notes: Review 2 Plan

- **Branch:** `review-1-remediation`
- **Plan:** `review/independent-review-2.md`, Part B
- **Date:** 2026-11-28

## Status by phase

| Phase | Status | Where |
|---|---|---|
| 0: preserve the independent cross-check | Done | `review/independent/` (scripts, `README.md`, `reference/`) |
| 1: certified membership core | Done | `R/uc_binary_exact.R`: `uc_certify()`, `uc_certificate_allowed()`, rewritten `uc_membership_check()` |
| 2: certified ATE | Done | `uc_ate_bracket()`, `uc_ate_gap_certify()`, rewritten `uc_ate_feasible()` and `uc_ate_bounds()` |
| 3: tests | Done | `tests/test_uc_binary_exact.R` (fast, about 45 s); `tests/test_uc_certified_slow.R` (`UC_SLOW_TESTS=1`) |
| 4: Lean | L1, L2 and L6 done; L3–L5 (optional) not done | `BinaryCubeAlgebraic.lean`, `BinaryCubeElimination.lean`, `BinaryCube.lean` |
| 5: benchmarks and cache | Done | `R/certify_benchmarks.R`, `vignettes/cache/uc_benchmarks.rds` |
| 6: vignette, README, exploratory scripts | Done | `vignettes/uc_binary_characterization.Rmd`, `README.md`, `R/EXPLORATORY.md` |
| 7: final verification | See "Verification" below | |

## Departures from the plan, and additions

1. **lp_solve stalls (not anticipated in the plan).** On g754 one node LP made lp_solve cycle indefinitely with its default scaling (196). Every LP call now has a 2 s timeout and is retried with scaling 4, then 0 (`.uc_lp()`). A node whose LP still fails is **never** pruned; it is split on its widest interval. An early prototype pruned such nodes, which is unsound; that prototype was never committed.
2. **Exact mode renormalizes p.** The exact rational sum of eight doubles is generally not exactly 1. If it were left as is, every distribution would have a tiny positive exact distance to the model. Exact mode therefore converts a double-precision p to rationals and renormalizes it exactly. The certificate is for that rational distribution, which differs from the input by about 1e-16. Rational input (`gmp::bigq`) is used as given.
3. **Exact-mode pruning also needs the floating-point bound.** A box is discarded only if its floating-point residual exceeds `tol_prune` **and** the exact Lagrangian bound (or the `rcdd::lpcdd` re-solve) is positive. The `lpcdd` fallback was implemented, but it was never triggered on the benchmark cases.
4. **Witness acceptance uses the L1 residual.** The plan specified an L∞ residual ≤ `tol_member`. The code uses the L1 transport residual ≤ `tol_member` = 1e-10, which is stricter.
5. **How the outer ATE bound is certified exactly.** The plan proposed exact bounds at every discarded node. Instead, `uc_ate_bracket(exact = TRUE)` runs the floating-point bracket and then one exact `uc_certify()` over the range [outer + gap_tol, 1] (or the mirror image for the lower bound). A `non_member` result proves that no realization has an ATE beyond that point. The rigour is the same, and the code is simpler.
6. **Gap search in `uc_ate_bounds()`.** For each run of infeasible grid points, the code first tries to certify the wide interval between the neighbouring feasible values (shrunk by `gap_tol`). If that fails, it tries the run itself.
7. **`pure = TRUE` keeps the Evans check.** It drops the side certificates (k159, cross-ratio) but keeps Evans 4.2, which is exactly the Orbit-1 cuts present in every relaxation.
8. **Modes.** `mode = "custom"` with `cut_rows` was added for arbitrary cut families. `evans_only` now reports `passes` / `fails`, like the other relaxations.
9. **Fast certificates in exact mode.** They are not used, because they rely on floating-point comparisons and square roots. The exact branch-and-bound decides everything.
10. **Lean L3–L5 (optional) were not done.** The vignette and README therefore credit to R the 204-cut reduction, the 104-cut decoupling and the cross-ratio law's restriction to full mode.
11. **Escalation on `unknown` (an addition).** g74 is within about 1e-9 of the UC model: its distance lies between `tol_member` (1e-10) and `tol_prune` (1e-7). The floating-point search returns `unknown` after 20,000 nodes. `uc_membership_check()` and `uc_ate_feasible()` now retry once in exact mode with `tol_prune = 1e-11` (budget of 5,000 nodes / 300 s). That run certifies g74 as `non_member` in 170 nodes, with distance ≥ 2.3e-10. **This corrects the independent reference:** the Python solver had classified g74 as UC because HiGHS returned a slightly negative residual. `review/independent/reference/classification.csv` was corrected, and the benchmark has **32** gaps rather than the 31 listed in Review 2's D1.
12. **Witness acceptance no longer trusts LP objectives (a bug found by the monotonicity test).** The slow test's per-gap monotonicity check (T6) found g754 *failing* the 106-cut relaxation but *passing* the 126-cut superset. The cause: with lp_solve's default scaling (196), the LP that scores a fixed witness returned "optimal, objective 0" at a point violating the constraints that pin M = α⊗β by 4.5e-7. Two fixes:
    - Witnesses are now scored a posteriori, in R. In full mode this is the L1 distance from p to the distribution of an explicit transport plan (clipped to its bounds, so it is a genuine UC distribution); in relaxation mode it is the total cut violation computed directly. An inaccurate LP can therefore only reject a true witness, never accept a false one.
    - Geometric scaling (4) is now lp_solve's first choice, with 0 and 196 as fallbacks.

    The entire cache was recomputed after this fix. A fast regression test (g754 under the 126 cuts) was added.
13. **The "All 204 cuts" column of the relaxation table uses the transport formulation.** The 204 cuts are equivalent to UC, but the acceptance tolerance applies to different residuals in the two forms. In cut form at 1e-10, g74 cannot be separated from the model; in transport form it is certified non-UC.

## Results (`vignettes/cache/uc_benchmarks.rds`)

**Gaps.** Of the 1,000 `set.seed(999)` Dirichlet(0.12) draws, 643 pass Evans 4.2. Together with `anti_40_50` and `p_diag`, **32 are certified non-UC**:

| Certificate | Count |
|---|---|
| floating-point branch-and-bound | 26 |
| exact escalation (g74) | 1 |
| cross-ratio | 1 |
| `uc_k159_poly` | 4 |

The other 613 are certified UC with witnesses. All 32, plus the 29 slice points not refuted by Evans 4.2, are also certified `non_member` **in exact rational arithmetic**, with distance lower bounds from 2.9e-10 (g74) to 5.6e-3. Compared with Review 2's D1, g74 is new.

**Slices** (identical to D2 and D3):
- Fig 4.1B: of 95 Evans-passing points, 93 are UC and 2 are not.
- Fig 4.3: of 222 points passing `uc_k159_poly`, 198 are UC and 24 are not.

The improved heuristic search alone, at the vignette's original restart counts, still finds no witness for 30 of the 93 and 45 of the 198 UC points respectively.

**Specificity.** On 917 true-UC distributions in five sets, the certified procedure returns **0 `non_member` and 0 `unknown`**. Number of points with no witness found by the heuristic search alone, by restart count:

| Set | n | 6 restarts | 25 restarts | 200 restarts |
|---|---|---|---|---|
| S1 interior | 200 | 0 | 0 | |
| S2 deterministic kernels | 300 | 6 | 0 | |
| S3 faces | 100 | 8 | 7 | |
| S4 near-boundary | 26 | 19 | 19 | 18 |
| S5 slice members | 291 | 184 | 52 | |

**Relaxations** (pure cut families, gaps caught out of 32):

| Family | Caught |
|---|---|
| Orbit 1 (Evans 4.2) | 0 |
| `uc_k159_poly` | 4 |
| Orbits 1 + 24 | 11 |
| Orbits 1 + 7 | 24 |
| 104 decoupled | 25 |
| 106 (104 + Orbit 24) | 26 |
| 126-cut relaxation | 29 |
| All 204 cuts | 32 |

The verdicts are monotone. One verdict is `unknown`: g74 under Orbits 1 + 24, even with a 60,000-node exact budget. Before the item-12 fix, the counts for Orbits 1 + 7, 104, 106 and 126 were 22, 24, 25 and 27; the higher counts now are the true ones.

**ATE.** The brackets match D5 to about 1e-4 for draws 3, 6, 11 and 12 and for `p_ok`. Draw 12's upper bound is now 0.6349 (inner) / 0.6350 (outer); the original Fig 6.2 showed 0.6315. `p4545` has the certified gap [−0.7999, −0.0001] and `disconnected = TRUE`. On draw 3, 21 of the 25 profile points are feasible and 4 are certified infeasible.

**Runtime of `R/certify_benchmarks.R`.** About 57 min in total:

| Component | Time |
|---|---|
| gaps | 312 s |
| slices | 454 s |
| anatomy | 63 s |
| ate | 56 s |
| specificity | 876 s |
| relaxations | 951 s |
| exact | 695 s |

This is over the plan's 15-minute target, mainly because of the heuristic-only specificity columns, the relaxation searches and the exact certificates. The vignette reads the cache and renders in about 9 s.

## Verification (Phase 7)

1. `lake build UCConstraints UCConstraints.Test.Smoke`: all targets up to date; the 34 smoke-test theorems use only `[propext, Classical.choice, Quot.sound]`; no `sorry`.
2. `Rscript tests/test_uc_binary_exact.R`: passes in about 65 s.
3. `UC_SLOW_TESTS=1 UC_SLOW_FROM_CACHE=1 Rscript tests/test_uc_certified_slow.R`: passes. This run checked the cache, which was produced by the final module code. No module code changed after the last recomputation; only tests, the vignette and `uc_bench_exact()` were added. A full recompute (`UC_SLOW_TESTS=1` without `UC_SLOW_FROM_CACHE`) takes about an hour and was not repeated separately.
4. Independent cross-check: the R classification agrees with `review/independent/reference/` on every distribution in D1–D4, after the documented g74 correction.
5. The vignette renders from the cache with no errors, and no hard-coded count vectors remain.
6. Text audit: "sharp" and "crescent" appear only in historical references; "exact" is used only for the Lean equivalences, the (s,t) step and exact-mode certification.

## Post-audit fixes (before merge to `master`)

An independent pre-merge audit of `review-1-remediation` (including a standalone pure-Python `fractions.Fraction` verification of all 199 leaf boxes of the `g74` exact-mode certificate, confirming exact 8D partition volume = 1 and minimum L1 distance bound 2.88079e-10 with zero discrepancy against `.uc_safe_bound()`) identified three bugs in `R/uc_binary_exact.R` and several minor items, all fixed before merge:

1. **`uc_ate_bracket()` outer bound soundness:** boxes pruned via `v <= inc + gap_tol` (or tight-skipped via `inc >= ub[k] - gap_tol`) were previously discarded without recording their upper bounds, so an empty open queue collapsed `outer` down to `inc` (violating `outer` on coarse `gap_tol` runs). `uc_ate_bracket()` now tracks `pruned_ub` across all pruned/skipped nodes and sets `outer <- max(open_ub, pruned_ub, inc)` (and accepts `init_witness` from `uc_ate_bounds()`).
2. **Evans-failing inputs under `exact = TRUE` or Orbit-1-free custom relaxations:** `.uc_search_witness()` now returns `found = FALSE` immediately when `!uc_evans_bounds(p)$ok` instead of indexing `NULL` bounds.
3. **`uc_ate_feasible()` Evans gating:** the Evans ATE interval check is now gated behind `uc_certificate_allowed("evans", kind, rows)` (and `uc_ate_feasible()` accepts `pure = FALSE`).
4. **Robustness & polish:** `uc_membership_check()` and `uc_ate_feasible()` now preserve `gmp::bigq` inputs in exact mode; `.uc_safe_bound()` guards non-finite duals; `.uc_bnb_problem()` validates `ate_range` and scales its slack upper bound; zero-sum vectors are guarded in witness scoring; the vignette computes the `g74` bound dynamically and truncates lower bounds downward in scientific notation; Fig 4.3's `pK159` annotation was nudged off the hyperbola; and `review/independent/README.md` notes which historical R scripts target `master`. The ATE cache component (`R/certify_benchmarks.R ate`) was refreshed, fast and slow tests re-passed, and the vignette re-rendered cleanly.
