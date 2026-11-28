# Independent Review 2: Assessment of the Response and a Complete Implementation Plan

- **Reviews:** `response-to-review-1.md` (a remediation proposal; no code changes applied)
- **Against:** commit `61b8fa2` (`master`) and `independent-review-1.md`
- **Date:** 2026-11-28
- **Reviewer:** Claude (independent review requested by Michael Sachs). No repository files were changed apart from adding this one.

## Summary

The response accepts every finding of Review 1, and most of its proposed fixes point the right way. As a plan, though, it is not yet good enough to implement:

- it states three things about the code that are false (A1–A3);
- it understates one result (A4);
- it doesn't address the specificity ("0 false rejections") claim at all (A5);
- it never says what "certified" means numerically (A6);
- its three-valued status has no meaning for relaxation modes (A7);
- it has no plan for validating the new solver (A8) or for runtime (A9);
- several smaller fixes are incomplete (A10–A15).

Part A lists each deficiency and how it must be corrected. Part B replaces the response's three-step execution order with a complete, phased implementation plan, with an API, a tolerance policy, algorithm specifications and acceptance criteria. Part C maps every finding from both reviews to a plan task, and Part D gives reference values to test the implementation against.

---

## Part A: Deficiencies in `response-to-review-1.md`

### A1. False statement: the decoupled lemmas are not used anywhere in Lean (response P9.2)

**The response says** that Lean applies `exists_decoupled_st_iff` / `exists_decoupled_st_eliminated_iff` inside `uc_orbit1_orbit7_4d_necessary`.

**In fact** nothing outside their own definitions uses either lemma (the only reference is `BinaryCubeElimination.lean:102`, inside the proof of the second lemma). `uc_orbit1_orbit7_4d_necessary` (`:420`) is proved directly from `binary_UC_iff_cuts`, the four Orbit-7 cut lemmas and single-cell cuts. Its own docstring (`:416`, "Using `exists_decoupled_st_eliminated_iff`…") is therefore also wrong. Review 1 missed this.

**Required correction:** fix the docstrings at `:54–58` ("as holds for all `104` cuts"), `:82` and `:416`, and Rmd:55. Then either leave the two lemmas as general utilities, or use them in a real theorem about the 104-cut relaxation (task L3).

### A2. False statement: how R decides "in UC" (response P1)

**The response says** that `in_uc = TRUE` is certified by `uc_verify_witness()`.

**In fact** `in_uc` is `hit` (`R/uc_binary_exact.R:548–570`), which is set only when the 204-cut check `try_cand()` passes at tolerance 1e-9. `uc_verify_witness()` runs afterwards (`:568`) and its result never feeds into the decision.

- In `full` mode this happens to be equivalent, because the 204 facets are exact (Review 1, method item 3).
- In relaxation modes, `in_uc = TRUE` is returned even when the transport LP fails: for g300 in `relaxation_126` the LP L∞ error is 1.2e-3.

**Required correction:** the new design must state which check accepts a point (B1.1), and relaxation modes must never report membership (A7).

### A3. The proposed gating of certificates can't be applied to the cross-ratio check (response P6)

**The response proposes** applying each fast certificate only when the active cut set "contains the orbits used in their Lean proof".

**That works for two of the three certificates:**
- `uc_k159_poly` uses only cuts 99, 127 and 176 (Orbit 1) and 141 and 143 (Orbit 7), plus their symmetric images. It is valid whenever the cut set contains Orbits 1 and 7.
- The Evans check is exactly the 8 Orbit-1 cuts.

**It doesn't work for the cross-ratio law.** `antidiag_face_cross_ratio` (`BinaryCube.lean:437` onwards) works from the full bilinear model: it uses `ucForward`, the kernel `q`, and bounds derived from `hp_eq`. There is no cut set it belongs to.

**Required correction:** use the cross-ratio certificate in `full` mode only, unless it is re-proved from an explicit cut subset (optional task L5). See the gating table in B1.4.

### A4. The Fig 4.1A Evans failure is understated (response P2)

**The response says** Evans 4.2 "fails near corners such as (0.80, 0.05)".

**In fact** it fails on 3,512 of 4,656 grid points (step 0.01), about 75% of the ε = 0 triangle. The rewritten text must not describe the failure as limited to corners.

### A5. The specificity claim isn't addressed, and the strongest evidence is left out

**The claims at issue:** "0 false rejections" (Rmd:328, Rmd:419 caption, Rmd:493) and "zero false rejections on sparse UC draws" (README:18). The response doesn't mention them.

**Evidence the response omits:** it cites only the vignette's low-restart figure cases (6 and 22 restarts), which makes the problem look like too few restarts. Review 1 also found that at the **default** 25 restarts R rejects 20 of 26 certified-UC near-boundary points, and that 11 cleanly verified points are still rejected at **200** restarts.

**Further:** P7 calls the 31-gap set "complete". It is complete only relative to the 643 Evans-passing draws of the `set.seed(999)` benchmark.

**Required correction:** a redesigned specificity benchmark with face and near-boundary UC sets, and measured rates in place of the unconditional "0" (task B5.2).

### A6. "Certified" is never defined numerically

**The problem:** the proposal says "certified" and "up to LP tolerance" without defining either. lpSolve works in floating point, and five of the gaps have cells of 3.6e-17 to 2.3e-8, below any meaningful solver tolerance. The response's overall assessment ("all non-membership verdicts on the 26 reported gaps hold cleanly") also rests on Review 1's floating-point solver; it has not been re-established.

**Required correction:** a tolerance policy (B0.2) giving each status a quantitative meaning:
- non-membership comes with a lower bound on the L1 distance from p to the UC model;
- membership comes with a witness residual;
- an optional exact-arithmetic mode rigorously certifies non-membership (B1.2).

### A7. The three-valued status has no meaning in relaxation modes, and the relaxation solver is a different problem

**The problem:** in `decoupled_104` and `relaxation_126`, "member" can only mean "passes the relaxation". The response maps `in_uc` straight to `status`, which would carry the A2 conflation over into the new API. Also, certifying a cut-subset relaxation needs a branch-and-bound whose node LPs use the subset of cut inequalities in place of the exact transport constraints. The response proposes only the transport version.

**Required correction:** B0.1 (status vocabulary per mode) and B1.3 (relaxation solver).

### A8. There is no plan to validate the new solver, and the independent check scripts are not preserved

**The problem:** a new certified solver needs checking against results obtained independently. The only independent implementation (Review 1's Python solver and its reference results) lives in a temporary scratchpad and will be lost.

**Required correction:** Phase 0 copies the independent scripts and reference outputs into the repository. Phase 3 adds regression tests against the reference values in Part D.

### A9. Runtime isn't considered

**Measured:** lpSolve takes about 2.7 ms per node-sized LP (56 variables, about 100 constraints). Over 652 distributions, Review 1's solver needed a median of 1 node, a 95th percentile of 93 nodes and a maximum of 4,694 nodes (g741, 42 s in Python/HiGHS), taking 180 s in total.

**The problem:** the vignette would certify about 95 + 222 slice points, 643 benchmark draws, the specificity sets and the ATE brackets. Doing that inline makes rendering slow, and exact mode is 10–100× slower again.

**Required correction:** precompute and cache certified results (task B5.1), with the vignette loading the cache by default.

### A10. The P3 fix risks cherry-picking a slice

**The problem:** proposing "a thinner slice such as ε = 0.02 … where genuine non-convexity is certified" means choosing the slice after seeing results. Non-convexity in a slice also needs a specific certificate: two certified members with a certified non-member on the segment between them.

**Required correction:** drop the "non-convex crescent" claim from Fig 4.1B (non-convexity is already proved in Lean on the anti-diagonal face). If a slice illustration is wanted, use the pre-registered slice (ε = 0.08) and show the certified triple explicitly (task V4).

### A11. Connectedness isn't certified either, and Fig 6.2A is unaddressed (response P5)

**The problem:** a grid can't prove that the identified ATE set is connected, any more than it can prove a gap. A `FALSE` disconnected flag only means no gap was certified. Separately, Fig 6.2A plots the heuristic `margin` from `uc_ate_feasible()` with the axis label "Max-cut margin (feasible iff >= 0)" (Rmd:560), which is false whenever the search fails. The response doesn't mention this panel.

**Required correction:** report certified gaps explicitly as intervals with no feasible ATE, state that connectedness is not certified, and replace Fig 6.2A (task V9).

### A12. The P10.1 margin fix is incomplete

**The problem:** removing `min(-1e-6, r$margin)` (`:524`, `:695`) isn't enough. The objective mixes two units: the width of the feasible t-interval when the (s,t) step fails, and minus the maximum cut violation when it succeeds. Flat `-1` values also remain for an empty a-range (`:518`, `:689`) and for a negative α or β (`:529`, `:700`).

**Required correction:** one continuous merit function (B1.5).

### A13. README specifics aren't listed

**The problem:** README lines that need rewording:
- `:14`: "strict incompleteness of `{Orbit 1, Orbit 24}`", which the current Lean statement does not state;
- `:17`: "exact" and "sharp" applied to the heuristic solvers;
- `:18`: "zero false rejections".

**Required correction:** task V12.

### A14. The exploratory scripts aren't addressed

**The problem:** `R/41`–`R/47` carry outdated conclusions reached by the same heuristic search, for example R/46's list of "true non-UC" gaps (`uc_4d_verified`) and the coverage tables in R/42 and R/47. Nothing marks them as superseded.

**Required correction:** task V13.

### A15. Smaller omissions

- **The relaxation counts must be monotone.** Any cut family must catch at least as many gaps as each of its subsets. That property should be an explicit test, so the 106-vs-126 contradiction can't recur (task T6).
- **The new Lean statement needs a link to R.** The restated `orbit24_incomplete_for_UC` should come with an R test confirming that its explicit (U₀, U₁) pairs are exactly R's Orbit-1 and Orbit-24 rows (task T7).
- **Fig 4.4 isn't covered by the P-items.** The diagnostic matrix uses relaxation modes (Rmd:361–363). It appears in the response's execution order but not in its P-items; task V6 covers it.

---

## Part B: Implementation Plan

### B0. Design decisions (settle these before writing code)

#### B0.1 Status vocabulary

| Mode | Possible `status` | `in_uc` (kept for compatibility) |
|---|---|---|
| `full` | `"member"`, `"non_member"`, `"unknown"` | `TRUE`, `FALSE`, `NA` |
| relaxation (`decoupled_104`, `relaxation_126`, custom `cut_rows`) | `"passes"`, `"fails"`, `"unknown"` | **not returned** (removed for these modes) |

Every result also carries:
- `certificate`: one of `"witness"`, `"evans"`, `"cross_ratio"`, `"k159"`, `"bnb"`, `"bnb_exact"`;
- `distance_lb`: a certified lower bound on the L1 distance to the model (or relaxation), for `non_member` / `fails`;
- `witness_residual` and `witness`: for `member` / `passes`;
- `budget`: nodes, LPs, seconds, open nodes, and the smallest bound among open nodes, for `unknown`.

All internal and vignette callers switch to `status` (or `isTRUE(in_uc)`), because `in_uc` can now be `NA`.

#### B0.2 Tolerance policy

| Symbol | Default | Meaning |
|---|---|---|
| `tol_member` | 1e-10 | `member` requires a witness (α, β, q) whose transport residual is ≤ `tol_member` in the L∞ norm, checked by `uc_verify_witness()`. In `full` mode this check, not the cut check, makes the decision. |
| `tol_prune` | 1e-7 | Floating-point mode discards a box only if its relaxed L1 residual exceeds `tol_prune`. A floating-point `non_member` therefore means: no (α, β, q) reproduces p within L1 distance `tol_prune` (up to the LP solver's accuracy). |
| `exact = TRUE` | off | A box is discarded only if a bound computed exactly in rational arithmetic (B1.2) is positive. `non_member` is then rigorous for p as stored (doubles are exact dyadic rationals), or for a `gmp::bigq` p passed in. |
| `max_nodes`, `time_limit` | 20,000; `Inf` | When either budget runs out, return `unknown` with the budget fields. |

`distance_lb` is the smallest bound over all discarded leaf boxes. It is a certified lower bound on min ‖p − forward(α, β, q)‖₁ (rigorous in exact mode).

#### B0.3 Choice of LP solver

The default is lpSolve, already a dependency and about 2.7 ms per node LP. If the `highs` CRAN package is installed, it is used optionally behind `getOption("uc.lp_solver")` (it isn't installed here). Note that `lpSolve::lp()` only supports nonnegative variables, so box bounds become explicit constraint rows; the exact bound in B1.2 uses the implied finite bounds [0, 1].

### Phase 0: Preserve the independent cross-check (do first)

| Task | Deliverable |
|---|---|
| P0.1 | Copy all of Review 1's check scripts into `review/independent/`, with a `README.md` giving dependencies (Python 3, NumPy, SciPy ≥ 1.9 for HiGHS; R with rcdd and lpSolve). The core scripts: `mccormick.py` (membership solver), `ate_bnb.py` (ATE brackets), `oracle.py` (Lipschitz grid version, slow), `dump.R` (benchmark CSV). The checks: `chk_cuts.R`, `chk_misc.R`, `chk_mono.R`, `chk_figs.R`, `chk_extra.R`, `diag.R`. The slice and witness scripts: `slice.R`, `slice.py`, `slice_w.py`, `slice_w.R`, `slice43.R`, `slice43.py`, `slice43_w.py`, `slice43_v.R`, `slice43_r.R`. The boundary and ATE checks: `boundary.py`, `bnd.R`, `bnd_w.py`, `bnd_v.R`, `w12.py`, `w12.R`. |
| P0.2 | Save the reference outputs as CSV in `review/independent/reference/`: the classification of all 652 distributions, both slices with their witnesses, the near-boundary points with their λ values, and the ATE brackets. Part D lists the key values. |
| P0.3 | Strip anything specific to the scratchpad (absolute paths), and make the scripts read `dists.csv` from a path given as an argument. |

**Acceptance:** `python3 review/independent/mccormick.py reference/dists.csv 20000` reproduces the D1 classification.

### Phase 1: The certified membership core (`R/uc_binary_exact.R`)

#### B1.1 `uc_certify()`: spatial branch-and-bound over (α, β)

Signature: `uc_certify(p, mode = c("full", "relaxation"), cut_rows = NULL, max_nodes = 20000L, time_limit = Inf, tol_prune = 1e-7, tol_member = 1e-10, exact = FALSE, warm_start = NULL)`

**Node LP** for a box B = [αL, αU] × [βL, βU]. The variables are α (4), β (4), M (16, standing in for α⊗β), w0 (16, the mass sent to x = 0) and e⁺, e⁻ (8 each):

- *Equalities:* Σα = 1; Σβ = 1; Σ_j M_ij = α_i; Σ_i M_ij = β_j.
- *Full mode:* the exact transport balances, Σ_{rz(0)=z, ry(0)=y} w0_ij + e⁺ − e⁻ = p(0,y,z) and Σ_{rz(1)=z, ry(1)=y} (M_ij − w0_ij) + e⁺ − e⁻ = p(1,y,z), with 0 ≤ w0 ≤ M.
- *Relaxation mode:* replace the transport block with `cuts$M[k, ] · vec(M) − cuts$P[k, ] · p ≤ e_k` for k in `cut_rows`, with e ≥ 0.
- *McCormick envelopes* for every (i, j):
  M ≥ αL_i β_j + α_i βL_j − αL_i βL_j;
  M ≥ αU_i β_j + α_i βU_j − αU_i βU_j;
  M ≤ αU_i β_j + α_i βL_j − αU_i βL_j;
  M ≤ αL_i β_j + α_i βU_j − αL_i βU_j.
- *Bounds:* α, β within the box; M_ij ∈ [αL_i βL_j, αU_i βU_j]; w0 ∈ [0, 1]; e ∈ [0, 1].
- *Objective:* minimize Σe, the L1 residual (or the total cut slack in relaxation mode).

**Search:**
1. Start with fast certificates gated by mode (B1.4), then an optional warm start (B1.5). A witness found here gives `member` or `passes` straight away.
2. Process boxes best-first, ordered by relaxed residual (smallest first).
3. At each box, take (α, β) from the LP solution and compute the exact fixed-M transport residual. If it is ≤ `tol_member`, return `member`. Every 25 nodes, while the bound is below 1e-6, polish (α, β) with alternating exact LPs (fix β and solve for α, then fix α and solve for β).
4. Otherwise branch on the pair (i, j) with the largest gap |M_ij − α_i β_j|. Split whichever of α_i, β_j has the wider interval, at its midpoint. Midpoints stay dyadic, which the exact mode relies on.
5. Discard a child box if its relaxed residual exceeds `tol_prune` (floating-point mode), if its exact bound is positive (exact mode), or if its bounds are inconsistent (ΣαL > 1, ΣαU < 1, and the same for β).
6. When the queue is empty, return `non_member` / `fails` with `distance_lb`. When the budget runs out, return `unknown`.

Appendix 1 gives pseudocode. Review 1's Python solver uses the same node LP, branching rule and best-first search, in floating-point mode only, without the face warm start. It settled all 652 benchmark distributions, every Evans-passing slice point and all final near-boundary points (D1–D4).

#### B1.2 Exact mode: rigorous bounds for discarded boxes

Write the node LP as min cᵀv subject to Av = b, Gv ≤ h, ℓ ≤ v ≤ u, with all bounds finite (use [0, 1] for every variable; the box bounds are dyadic). For **any** y and any z ≥ 0:

  cᵀv ≥ bᵀy − hᵀz + Σ_j min(d_j ℓ_j, d_j u_j),  where d = c − Aᵀy + Gᵀz.

Take y and z from the LP duals (`lp(..., compute.sens = TRUE)$duals`), clip z at 0, convert everything to `gmp::bigq`, and evaluate the right-hand side exactly. This is the standard "safe bound" of Neumaier & Shcherbina (2004).

- It is **fail-safe:** a wrong dual sign or a poor dual only makes the bound weaker, so the box is not discarded and the search continues. It can never discard a feasible box.
- **Fallback:** if the bound is ≤ 0 but the floating-point residual is above `tol_prune`, re-solve that box's LP in exact rationals with `rcdd::lpcdd()` (rcdd's rational solver handles LPs of this size).
- **Inputs given as rationals:** `pK159`, `p4050` and similar can be passed as `bigq`, so the certificate applies to the exact rational distribution.
- **Exact membership** is optional. Rationalize the witness (α, β) and solve the transport feasibility LP in rationals with `rcdd::lpcdd()`. This succeeds for rational boundary witnesses such as `p4545`. Otherwise report `member` with `witness_residual`. The asymmetry is inherent: non-membership is an open condition and can be certified exactly, whereas membership at the boundary in general can't be.

#### B1.3 Relaxation mode

This is B1.1 with the cut-subset node LP. The status vocabulary is `passes`, `fails` or `unknown`, with no side certificates unless the gating rules allow them. A `pure = TRUE` flag turns off all side certificates, which is what the Fig 4.5B counts need.

#### B1.4 Rules for using the fast certificates

| Certificate | Lean basis | Valid when the active constraints contain |
|---|---|---|
| Evans (`uc_evans_bounds`) | `inUCModel_implies_evansSingleCell`; Evans is exactly the 8 Orbit-1 cuts | Orbit 1 |
| `uc_k159_poly_check` | `uc_k159_poly` (cuts 99, 127, 176 in Orbit 1; 141, 143 in Orbit 7; all 16 symmetric images) | Orbits 1 and 7 |
| `uc_antidiag_cross_ratio_check` | `antidiag_face_cross_ratio` (uses the full bilinear model) | **full mode only** |

Implement this as a function `uc_certificate_allowed(cert, cut_rows)` that compares orbit membership, and use it in both `uc_membership_check()` and `uc_ate_feasible()`. The current code (`:483–495`, `:654–665`) applies k159 in every mode and the cross-ratio check in `relaxation_126`; both must change.

#### B1.5 Keep the heuristic only as a fast primal search

`uc_membership_check()` stays the user-facing entry point. Its steps:
1. Run the gated certificates.
2. Run the existing Nelder–Mead search as a fast way to find a witness, improved in three ways:
   - **Starting points:** try every face of the 4D search box (3⁴ = 81 points, each coordinate at 0, 0.5 or 1), not just the 16 corners and the centre.
   - **Merit function:** use one continuous merit and remove the floors and the flat values. For fixed (a0, a1, b0, b1), take m(a) = max over the candidate s of [t_hi(s) − t_lo(s)], which is the width of the t-interval and is positive when feasible. When the a-range is empty, use −(width of the gap in a). When α or β goes negative, use the most negative entry. Never use −1 or −1e-6 constants.
   - **Polishing:** finish each Nelder–Mead endpoint with alternating exact LPs.
3. If no witness turns up, call `uc_certify()`.

The `heuristic_only = TRUE` option reproduces the old behaviour, but its "not found" result is labelled `unknown`, never `non_member`.

### Phase 2: Certified ATE (`R/uc_binary_exact.R`)

| Task | Specification |
|---|---|
| B2.1 `uc_ate_bracket(p, side, gap_tol = 1e-4, exact = FALSE, ...)` | Branch-and-bound that maximizes (or minimizes) ATE = β[3] − β[2] (R indexing (r(0), r(1)): ATE = β₀₁ − β₁₀) over the node LP with e⁺ = e⁻ = 0. Upper bound: the node LP value. Incumbent: the exact LP that fixes α from the node solution and optimizes over (β, w0); this gives a realizable ATE exactly. Stop when the outer bound minus the incumbent is ≤ `gap_tol`. Return `inner` (witnessed), `outer` (certified) and the witness. In exact mode, every discarded node needs an exact bound (B1.2) or exact infeasibility of its node LP (exact bound on the residual-minimizing version of the same box). |
| B2.2 `uc_ate_gap_certify(p, lo, hi)` | Run `uc_certify()` with the extra linear constraint lo ≤ β[3] − β[2] ≤ hi. A `non_member` result certifies that no realization has an ATE in [lo, hi]. |
| B2.3 `uc_ate_bounds()` rewrite | Return `inner = c(lo_in, hi_in)`, `outer = c(lo_out, hi_out)`, `certified_gaps` (a list of intervals) and `connectedness = "not_certified"`, plus `disconnected = TRUE` only if at least one certified gap lies strictly between two witnessed ATE values. Keep the grid scan only to suggest candidate gaps, each confirmed by B2.2. |
| B2.4 `uc_ate_feasible()` | Same status vocabulary as B0.1 (`feasible`, `infeasible`, `unknown`) and the same certificate gating; it calls B2.2 for a certified answer. |

### Phase 3: Tests (`tests/`)

Split the tests into `tests/test_uc_binary_exact.R` (fast, under 2 min) and `tests/test_uc_certified_slow.R` (gated by `UC_SLOW_TESTS=1`).

| Task | Test |
|---|---|
| T1 | The Lean examples: `p4050`, `pK159` and the midpoint (0, 0, 13/32, 7/32, 5/32, 7/32, 0, 0) are `non_member`; `p4545`, `p_c1`, `p_c2` and `p_ok` are `member`. `pK159` and `p4050` also pass in exact mode with `bigq` input. |
| T2 | Benchmark regression (slow): all 643 Evans-passing draws, `set.seed(999)` Dirichlet(0.12), give exactly the D1 classification. |
| T3 | Slice regression (slow): the D2 and D3 classifications. |
| T4 | Specificity (fast subset plus a slow full run): no certified `non_member` on any generator in B5.2. Any such result is a bug, not a statistic. |
| T5 | ATE brackets: the D5 values, to within 2e-4; `p4545` has a certified gap containing [−0.79, −0.01]. |
| T6 | Monotone relaxation counts: for the families O1 ⊂ O1+O7 ⊂ 104 ⊂ 106 ⊂ 126 ⊂ 204 and O1 ⊂ O1+O24 ⊂ 106, the number of gaps caught never decreases. |
| T7 | Lean–R consistency: the explicit (U₀, U₁) pairs in the restated `orbit24_incomplete_for_UC` (L1) are exactly R's Orbit-1 rows {1, 99, 127, 176, 195, 202, 203, 204} and Orbit-24 rows {142, 152}. |
| T8 | Gating: k159 is not applied in an O1+O24 relaxation; the cross-ratio check is not applied in any relaxation. |
| T9 | Status semantics: relaxation modes never return `member` or `in_uc`; `g300` in `relaxation_126` gives `passes`, and its witness's transport residual is above `tol_member`. |
| T10 | Existing structural tests (204 / 24 / 104 / 126) stay; the heuristic-only assertions (`:42–49`) are replaced by certified ones. |

### Phase 4: Lean (independent of Phases 1–3; can run in parallel)

| Task | Change |
|---|---|
| L1 | Restate `orbit24_incomplete_for_UC` (`BinaryCubeAlgebraic.lean:521`). Define `CutHolds p α β U₀ U₁` (the cut inequality for an explicit pair). Define `orbit1Pairs` as the 8 pairs (univ.erase (y,z), univ) for ξ = 0 and (univ, univ.erase (y,z)) for ξ = 1, and `orbit24Pairs` as ({(0,0),(1,1)}, {(0,0),(1,1)}) and ({(0,1),(1,0)}, {(0,1),(1,0)}). Prove `∃ p ∈ stdSimplex …, (∃ α ∈ …, ∃ β ∈ …, ∀ U ∈ orbit1Pairs ++ orbit24Pairs, CutHolds p α β U.1 U.2) ∧ ¬ InUCModel p`, using the existing witness `alphaOf (1/5) (1/5) (1/5)`, `betaOf (1/5) (4/5) 0`. Keep `pK159_passes_evans_and_orbit24` or derive it as a corollary. |
| L2 | Docstring fixes: `BinaryCubeElimination.lean:10` (`exists_mem_Icc_forall_iff` → `exists_Icc_bounds_iff`), `:54–58`, `:82` and `:416` (A1); `BinaryCube.lean:37` (attribute to Evans 2012, Thm 4.2 / Cor 4.3 as applied in §5; Prop 3.1 concerns the IV model). |
| L3 (optional) | Make the 104-cut decoupling formal. Define `decoupled104 : Finset (Finset (Bool×Bool) × Finset (Bool×Bool))` (the explicit list exported from R). Prove that every U in it has a cut left-hand side that is identically free of s, or identically free of t, as a polynomial identity in (a₀, a₁, b₀, b₁, s, t) (case split plus `ring`). Then state `decoupled104_relaxation_iff` by instantiating `exists_decoupled_st_eliminated_iff`. Without L3, the vignette must say the decoupling is computed in R. |
| L4 (optional) | Certify the 256 → 204 reduction. For each of the 52 non-facet cuts, give nonnegative rational multipliers over the facet cuts and the simplex constraints (exported from R's LP duals, then rationalized), and prove the implication with `linear_combination`. Without L4, the vignette credits the reduction to `rcdd`. |
| L5 (optional) | A cut-only proof of the cross-ratio law, which would allow its use in relaxations. Low priority. |
| L6 | Add the new theorems to `Test/Smoke.lean`, rerun `lake build UCConstraints UCConstraints.Test.Smoke`, and confirm only the axioms `[propext, Classical.choice, Quot.sound]` appear. |

### Phase 5: Benchmarks and cached results

| Task | Specification |
|---|---|
| B5.1 | `R/certify_benchmarks.R` computes every certified result the vignette uses and writes `vignettes/cache/*.rds` (status, certificate, distance_lb or witness_residual, budget). The vignette reads the cache unless `UC_RECOMPUTE=1`. Runtime targets: floating-point mode under about 15 min in total; exact mode only for the headline sets (the 31 gaps, the T1 cases, the 2 + 24 non-UC slice points). |
| B5.2 | Specificity sets, all certified `member` by `uc_certify()`: **S1** `uc_sample_true(alpha_shape = 0.2)` (existing); **S2** deterministic kernels q ∈ {0, 1} with Dirichlet(1) and (0.3) α, β; **S3** faces: α, β with random supports containing exact zeros, and deterministic q; **S4** near-boundary: p = (1 − λ) g + λ·uniform for each gap g, using the λ values in D4; **S5** the 155 + 43 UC members of the Fig 4.3 slice and the 64 + 29 of Fig 4.1B. Report, per set and per method (heuristic with 6 / 25 / 200 restarts; certified), the rates of false rejection and of `unknown`. |
| B5.3 | The gap benchmark: the certified classification of all 643 Evans-passing draws plus `anti_40_50` and `p_diag`, giving 31 gaps. For each gap report `distance_lb`, which flags the five tiny-mass gaps as near the tolerance. Keep the Alt-LP screen in the text only as history ("the original screen flagged 28 candidates, 26 of which are gaps; it missed 5"). |

### Phase 6: Vignette, README and the exploratory scripts

| Task | Location | Change |
|---|---|---|
| V1 | §2, Rmd:33–55 | Assign each step correctly. Lean: steps 1, 2 (the 256-cut equivalence), 3, and 4's t-elimination. `rcdd`: the 204/24 reduction (or Lean, if L4 is done). R algorithm: the s-elimination in `uc_exact_st_check()`. R certified branch-and-bound: the outer existential. R computation: the 104-cut decoupling (or Lean, if L3 is done). Remove "all formally proved". |
| V2 | §3 table, Rmd:70–78 | Orbit 1 = 8 cuts (4 per ξ). The {Orbit 1, Orbit 24} row cites the L1 statement. |
| V3 | §4.1A, Rmd:86–128 | Replace 0.90 with 0.95 everywhere (polygon, curve `x = (0.95 − y) y / (0.05 + y)`, the `keep` filter, the midpoint example, the title). Shade the true Evans region (√p001 + √p010 ≤ 1 and √p101 + √p110 ≤ 1). Rewrite Rmd:88: Evans holds on about 25% of the face, and UC is the curve inside it. |
| V4 | §4.1B, Rmd:89, 131–157 | Use certified classes: fails Evans / certified non-UC / UC / unknown. Expect 2 non-UC points (D2). Remove the "non-convex crescent" sentence. Optionally add a certified non-convexity triple on this same slice, if one exists. |
| V5 | §4.2, Rmd:166 | Orbit 24 has D0 = +4. |
| V6 | §4.3, Rmd:277–319; §4.4 Fig, Rmd:332–413 | Fig 4.3 uses certified classes (24 genuine non-UC points between the k159 polynomial and the full model; D3). The Fig 4.4 diagnostic matrix uses `pure = TRUE` certified relaxation statuses. |
| V7 | §4.4 text, Rmd:321–330 | The benchmark narrative per B5.3; specificity per B5.2 with measured rates. Remove "Exact 4D audit (catching local LP traps)". |
| V8 | §4.5, Rmd:415–455 | Panel A: relabel the IIS bar "necessary conditions only (not a characterization)"; describe CAD complexity qualitatively. Panel B: counts computed from the cache over the 31 gaps with `pure = TRUE` (no hard-coded vector). |
| V9 | §6, Rmd:516–615 | Show inner and outer brackets. `p4545` gets its certified gap, alongside the Lean result. Replace Panel A with the certified feasibility status per δ (feasible / certified infeasible / unknown), or relabel it as a heuristic search margin and drop "feasible iff ≥ 0". Rmd:529: remove the orbit attribution, or support it with an ablation: certified ATE brackets under cut-subset relaxations (B2.1 in relaxation mode). |
| V10 | §5.2, Rmd:485–506 | Counts computed dynamically. Remove "missed only g741" and the contradictory 106/126 statements. Fix "Orbit 1 (16 cuts)" (Rmd:489). |
| V11 | §5.3, Rmd:508–514 and captions | "Full exact check" becomes "certified check". Add the S2–S5 results. Replace every unconditional "0 false rejections" (Rmd:328, the Rmd:419 caption, Rmd:493). |
| V12 | README:14, :17, :18 | Describe the restated L1 theorem; "exact" only for the Lean equivalences, the (s,t) step and the certified branch-and-bound; replace "sharp" with "inner/outer certified brackets"; replace "zero false rejections" with a pointer to the measured specificity table. |
| V13 | `R/01`–`R/47` | Add `R/EXPLORATORY.md`: these scripts are a historical record; their conclusions about membership and coverage (R/41–47 in particular, including R/46's "true gaps") rest on the heuristic search and are superseded by `R/certify_benchmarks.R`. Add a one-line header to each of R/41–47 pointing to that file. |

### Phase 7: Final verification (acceptance gate)

1. `lake build UCConstraints UCConstraints.Test.Smoke`: all targets build, and only the three standard axioms appear.
2. `Rscript tests/test_uc_binary_exact.R` passes. `UC_SLOW_TESTS=1 Rscript tests/test_uc_certified_slow.R` passes.
3. `Rscript R/certify_benchmarks.R` reproduces D1–D5 exactly (classifications) or to within 2e-4 (ATE brackets).
4. The independent cross-check (`review/independent/`) agrees with the R certified solver on every distribution in D1–D4. Any disagreement blocks release until explained.
5. The vignette renders from the cache, every number in the text is computed, and `grep` finds no hard-coded count vectors.
6. A text audit: every "exact", "sharp", "certified" and "0 false rejections" in the README and vignette matches the B0 definitions.

### Order and dependencies

```
Phase 0 ──► Phase 1 ──► Phase 2 ──► Phase 3 ──► Phase 5 ──► Phase 6 ──► Phase 7
                 └───────────────────────────────────────────────▲
Phase 4 (Lean) runs in parallel; it must finish before V1, V2 and V12 in Phase 6.
```

Suggested commits: one per phase, on a feature branch.

### Risks and open decisions

| Risk or decision | Mitigation or recommendation |
|---|---|
| Some distributions stay `unknown` (extremely close to the boundary, for example the six Review 1 near-boundary witnesses that verified only to about 1e-8) | This is the correct output. Report `distance_lb` and `witness_residual`, and show `unknown` as its own class in the figures. |
| Exact mode is too slow for the full benchmark | Use it only for the headline sets (B5.1). If needed, replace gmp with interval arithmetic using directed rounding. |
| Keep or remove `in_uc` | Keep it for `full` mode (TRUE / FALSE / NA) for one release, warn that it is deprecated, and remove it from relaxation modes now. |
| lpSolve's numerical robustness on degenerate LPs | Exact mode is fail-safe (B1.2). In floating-point mode, cross-check against the independent solver (Phase 7.4). Use `highs` if it is available. |
| L3 and L4 are optional and may slip | The vignette wording (V1) must match whichever Lean results exist when it is written. |

---

## Part C: Traceability (every finding → task → check)

| Finding | Task(s) | Verified by |
|---|---|---|
| R1-P1 search ≠ certificate | B0.1, B0.2, B1.1, B1.2, B1.5 | T1–T4, Phase 7.3–7.4 |
| R1-P2 Fig 4.1A | V3 | Phase 7.5 render, visual check |
| R1-P3 Fig 4.1B | V4 (+A10) | T3, D2 |
| R1-P4 Fig 4.3 | V6 | T3, D3 |
| R1-P5 ATE bounds, `disconnected` flag | B2.1–B2.4, V9 (+A11) | T5, D5 |
| R1-P6 hard-coded and contradictory counts, certificate leakage | B1.3, B1.4, V8, V10 | T6, T8 |
| R1-P7 benchmark incomplete | B5.3, V7 | T2, D1 |
| R1-P8 orbit sizes and D0 | V2, V5, V10 | Phase 7.6 |
| R1-P9.1 `orbit24_incomplete_for_UC` | L1, V2, V12 | L6, T7 |
| R1-P9.2 decoupling not formal | L2, L3 (opt), V1 | L6 |
| R1-P9.3 204/24 reduction is from rcdd | L4 (opt), V1 | L6 |
| R1-P9.4 (s,t) attribution | V1 | Phase 7.6 |
| R1-P10.1 margin floor | B1.5 (+A12) | T9 |
| R1-P10.2 Fig 4.5A framing | V8 | Phase 7.6 |
| R1-P10.3, P10.4 docstrings | L2 | L6 |
| R1-P10.5 heuristic tests | T10 | Phase 7.2 |
| R1-P10.6 orbit attribution (Rmd:529) | V9 | ablation output or removed text |
| A1 decoupled lemmas unused | L2, L3 | L6 |
| A2 `in_uc` decided by cuts | B0.1, B0.2 | T9 |
| A3 gating undefined for cross-ratio | B1.4 | T8 |
| A4 Evans failure understated | V3 | Phase 7.6 |
| A5 specificity claim | B5.2, V11, V12 | T4 |
| A6 certification semantics | B0.2, B1.2 | T1 (exact), Phase 7.3 |
| A7 relaxation semantics | B0.1, B1.3 | T9 |
| A8 validation, preserving the scripts | Phase 0, T2–T5 | Phase 7.4 |
| A9 runtime | B5.1 | Phase 7.5 |
| A10 cherry-picked slice | V4 | review of the V4 text |
| A11 connectedness, Fig 6.2A | B2.3, V9 | T5 |
| A12 merit function | B1.5 | T9, heuristic regression |
| A13 README | V12 | Phase 7.6 |
| A14 exploratory scripts | V13 | file presence |
| A15 monotonicity, Lean–R link, Fig 4.4 | T6, T7, V6 | T6, T7 |

---

## Part D: Reference values (from Review 1's independent solver)

All values come from Review 1's floating-point McCormick solver (HiGHS, `tol_prune` = 1e-7). Every "member" has a witness re-checked with R's `uc_verify_witness()`.

**D1. Benchmark classification** (`set.seed(999)`, 1,000 Dirichlet(0.12) draws; 643 pass Evans 4.2)
- Non-UC (29 draws): `g159, g189, g218, g247, g266, g275, g300, g359, g441, g467, g511, g515, g516, g528, g635, g664, g705, g714, g741, g795, g855, g916, g961, g976` and the five missed by the screen, `g14, g710, g754, g838, g848`.
- Also non-UC: `anti_40_50`, `p_diag`, `pK159`.
- UC: every other Evans-passing draw, including `g335` and `g483`; also `p4545` and `p_ok`.
- Hardest cases: g741 (4,694 nodes), g664 (2,925), g754 (1,155). Median 1 node; 95th percentile 93.

**D2. Fig 4.1B slice** (ε = 0.08, 23 × 23 grid, 276 points in the simplex): 181 fail Evans. Of the 95 Evans-passing points, 93 are UC and 2 are non-UC, at grid indices (10, 5) and (10, 10), i.e. (p010, p101) ≈ (0.3536, 0.1627) and (0.3536, 0.3536).

**D3. Fig 4.3 slice** (15 × 15 grid, 225 points): 3 are refuted by `uc_k159_poly`. Of the 222 that pass it, 198 are UC and 24 are non-UC, at (i, j) = (1,3)–(1,8), (2,2)–(2,6), (3,1)–(3,4), (4,1)–(4,3), (5,1), (5,2), (6,1), (6,2), (7,1), (8,1), with u = (i − 1)·0.05/14 and v = (j − 1)·0.05/14.

**D4. Near-boundary members:** p = (1 − λ) g + λ·(1/8)·𝟙, at the first certified-member λ found by bisection:

| g | λ | g | λ | g | λ | g | λ |
|---|---|---|---|---|---|---|---|
| anti_40_50 | 0.031372 | g266 | 0.004944 | g515 | 0.025208 | g741 | 0.007812 |
| p_diag | 0.018921 | g275 | 0.090637 | g516 | 0.032104 | g795 | 0.312500 |
| g159 | 0.058044 | g300 | 0.002808 | g528 | 0.029053 | g855 | 0.032593 |
| g189 | 0.005005 | g359 | 0.012329 | g635 | 0.057739 | g916 | 0.027466 |
| g218 | 0.375000 | g441 | 0.013550 | g664 | 0.125000 | g961 | 0.075928 |
| g247 | 0.002747 | g467 | 0.107605 | g705 | 0.109985 | g976 | 0.010620 |
|  |  | g511 | 0.500000 | g714 | 0.437500 |  |  |

For g218, g511, g664, g714, g741 and g795 the bisection stopped early, so these points lie farther inside the model. Six witnesses (anti_40_50, g247, g300, g467, g516, g705) verified only to about 1e-8 and should be expected to come out `unknown` or `member` with a stated residual.

**D5. ATE brackets** (ATE = P(Y(1) = 1) − P(Y(0) = 1); `uc_sample_true(15, 0.3, seed = 7)`):

| Case | Evans 4.2 | Certified min (bracket) | Certified max (bracket) | R as shipped (Fig 6.2) |
|---|---|---|---|---|
| p4545 | [−0.8, 0] | −0.8 | 0 (Lean: set = {−0.8, 0}) | {−0.8, 0} |
| draw 3 | [−0.1684, 0.8316] | [−0.0802, −0.0800] | [0.8315, 0.8316] | [−0.0801, 0.8315] |
| draw 6 | [−0.7814, 0.2186] | [−0.7814, −0.7812] | [0.1832, 0.1833] | [−0.7813, 0.1832] |
| draw 11 | [−0.1704, 0.8192] | [−0.1432, −0.1430] | [0.8095, 0.8097] | [−0.1430, 0.8095] |
| draw 12 | [−0.2853, 0.7147] | [−0.2852, −0.2850] | **[0.6349, 0.6351]** | [−0.2851, **0.6315**] |
| p_ok | [−0.8695, 0.0395] | [−0.8566, −0.8565] | [0.0156, 0.0156] | [−0.8565, 0.0155] |

---

## Appendix 1: Pseudocode for `uc_certify()`

```text
input: p, mode, cut_rows, budgets, tolerances, exact
1  run gated certificates (B1.4); if refuted -> return non_member/fails (certificate = name)
2  run warm start (B1.5); if witness with residual <= tol_member -> return member/passes
3  root <- box(alphaL = 0, alphaU = 1, betaL = 0, betaU = 1)
4  (r, x) <- node_lp(root); if pruned(root, r) -> return non_member/fails, distance_lb = bound(root)
5  heap <- {(r, root, x)}; distance_lb <- +Inf
6  while heap not empty:
7      (r, B, x) <- pop smallest r
8      if budget exhausted -> return unknown (nodes, lps, time, |heap|+1, r)
9      (alpha, beta) <- x[alpha], x[beta]
10     if transport_residual(p, alpha (x) beta) <= tol_member -> return member/passes (witness)
11     every 25 nodes, if r < 1e-6: polish(alpha, beta) by alternating exact LPs; recheck line 10
12     (i, j) <- argmax |x[M_ij] - alpha_i beta_j|
13     split the wider of [alphaL_i, alphaU_i] or [betaL_j, betaU_j] at its (dyadic) midpoint -> B1, B2
14     for C in {B1, B2}:
15         if bounds of C are inconsistent: continue
16         (rc, xc) <- node_lp(C)
17         if pruned(C, rc): distance_lb <- min(distance_lb, bound(C)); continue
18         push (rc, C, xc)
19 return non_member/fails, distance_lb

pruned(C, rc):  float mode -> rc > tol_prune
                exact mode -> safe_bound(C, duals) > 0  (B1.2), else lpcdd exact re-solve > 0
bound(C):       float mode -> rc;  exact mode -> the exact bound
```

## Appendix 2: Why each certificate is valid

- **The McCormick node LP is a relaxation.** For any (α, β) in the box, setting M = α⊗β satisfies all four envelopes and the row and column sums. So the node LP's minimal residual is ≤ the true minimal transport residual over the box, and discarding a box with a positive relaxed residual discards no realization.
- **The safe bound (B1.2)** is weak duality written over finite variable bounds, so it holds for every y and every z ≥ 0. Computed exactly in rationals, a positive value proves the box is empty.
- **Convergence of the search.** As boxes shrink, the envelopes converge to α_i β_j (the error is at most the product of the two interval widths, divided by 4), so the relaxed residual converges to the true residual and the search ends. The exception is a p whose distance from the model is below the tolerances; that p returns `unknown`, which is the correct output.
- **`distance_lb`** is the smallest bound over the leaf boxes that cover the (α, β) space, so it is a lower bound on the distance from p to the model.
