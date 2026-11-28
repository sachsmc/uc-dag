# Independent Review 1

- **Reviewed:** commit `61b8fa2` (branch `master`), 2026-11-28
- **Scope:** Lean 4 formalization (`UCConstraints/`), R module (`R/uc_binary_exact.R`), tests (`tests/test_uc_binary_exact.R`), and vignette (`vignettes/uc_binary_characterization.Rmd`). The exploratory scripts `R/01`–`R/47` were read only where they produced claims the vignette uses.
- **Reviewer:** Claude (independent review requested by Michael Sachs). No repository files were changed apart from adding this one.

## Summary

The theory holds. The Lean statements are correct and build without `sorry`, the 204-cut reduction is correct, and an independent global solver confirms every non-membership claim in the 26-gap benchmark.

The problems are in the computational layer and in how the vignette presents it. `uc_membership_check()` and `uc_ate_feasible()` decide the outer 4D (or 3D) existential by a Nelder–Mead search with random restarts. When they return "in UC", that answer is certified by an explicit witness. When they return "not in UC", the search simply found no witness. The code and vignette call this "exact", but it is not. As a result, several figures show regions that are search artifacts, one "sharp" ATE bound is too narrow, and some counts in the vignette can't be reproduced or contradict each other. Several vignette statements also credit Lean with steps that were actually computed in R.

## How the checks were done

1. **Lean.** `lake build --no-build UCConstraints UCConstraints.Test.Smoke` reports all targets up to date. All 34 theorems in `Test/Smoke.lean` depend only on `[propext, Classical.choice, Quot.sound]`. I grepped for `sorry`, `admit`, `axiom` and `native_decide` and found none. I read each definition and main theorem statement against its intended meaning.
2. **Evans (2012) attribution.** I read arXiv:1209.2978v1. Section 5 applies Thm 4.2 / Cor 4.3 to the UC graph (Fig. 3). It concludes that, for each ξ, p(ξ,y,z) is compatible with a P\* under which Y ⊥ Z. That is exactly `EvansTheorem42`. The paper claims only that this condition is necessary.
3. **Cut enumeration.** I rebuilt the 256 Hall cuts independently and ran three LP checks:
   - every one of the 204 facets is among the 256;
   - no facet is redundant (dropping any one leaves a maximum violation ≥ 1/6);
   - the 204 facets plus the simplex constraints imply all 256 (maximum violation 0), for a general coupling table M, not only product tables.

   I also checked the orbit sizes, D0 values, and that each of the 104 "decoupled" cuts depends on only one of s or t.
4. **An independent global decision procedure.** I wrote it in Python with HiGHS, sharing no code or cut tables with the R module. It is a spatial branch-and-bound:
   - each product α_i β_j is relaxed by McCormick envelopes over a box of (α, β), and the transport constraints are kept exactly;
   - a box is discarded when the LP relaxation needs an L1 residual above 1e-7;
   - "UC" verdicts come with explicit (α, β) witnesses, which I re-checked with R's own `uc_verify_witness()`.

   A second version gives certified brackets for the ATE extremes. It maximizes the (linear) ATE over the relaxation, and gets feasible incumbents from the exact LP obtained by fixing α.
5. **Other checks.**
   - Closed-form `uc_evans_bounds()` against a 401×401 brute-force (a, b) grid on 300 random p: no mismatches.
   - Hand-derivation of the (s,t) elimination in `uc_exact_st_check()`.
   - 300 true UC draws with deterministic 0/1 treatment kernels.
   - Reruns of the vignette's slice figures and counts.

## What was verified (no action needed)

- `inUCModel_iff_inUCBilinear`, `binary_UC_iff_cuts`, the Evans single-cell equivalence, the cross-ratio law, incompleteness of Evans 4.2 (`p4050`), non-convexity, `uc_k159_poly`, `binary_UC_iff_5d_t_eliminated`, `inUCModelATE_iff_4d_t_eliminated` and `p4545_ate_iff` all state what they are meant to state.
- The 204 facets, 24 orbits, the 104 separable cuts and the 126-cut set are correct (see method item 3).
- All 26 benchmark gaps (`anti_40_50`, `p_diag` and the 24 `g*` draws) are non-UC according to the independent solver. `g335` and `g483` are UC.
- The solver agrees with every Lean-proved example: `anti_40_50` and `pK159` are not UC; `p4545` and `p_ok` are UC.
- The Lean witness for `pK159` satisfies every Orbit-1 and Orbit-24 cut and violates Orbit 7 (by 0.14), as claimed.
- `uc_evans_bounds()` and `uc_evans_ate_bounds()` are correct.
- `uc_exact_st_check()` is an exact algorithm for fixed (a0, a1, b0, b1), up to floating point. A non-empty feasible set in s always contains a denominator breakpoint or a root of one of the pairwise quadratics it checks.
- Every "in UC" answer from `uc_membership_check()` is backed by a witness that satisfies the 204 cuts (tolerance 1e-9).
- The k159 and cross-ratio certificates in R match their Lean statements, including the use of all 16 symmetries.
- 0 false rejections on 300 true UC draws with deterministic 0/1 kernels (Dirichlet shape 1 and 0.3).
- These ATE bounds match the certified values to about 1e-4: draws 3, 6 and 11 and `p_ok`. The narrowing over Evans for draw 3 (lower bound −0.080 vs −0.168) is real.
- The test suite passes (27 s).

---

## Problems and suggested fixes

Ordered from most to least serious.

### P1. "Not in UC" from the R membership check is not a certificate

**Where:** `R/uc_binary_exact.R:547–566` (corners, then Nelder–Mead restarts); the same pattern is in `uc_ate_feasible()` at `:718–738`. Also the vignette wording "exact", "certified", "Lean-verified pipeline" (Rmd §2 step 4, §4.5 ¶1, §5.2).

**Evidence:** these were run on distributions certified UC by the independent solver, with witnesses that R's own `uc_verify_witness()` accepts to below 1e-9.

| Test set | Certified UC | R accepts (as run) | R accepts (more restarts) |
|---|---|---|---|
| Fig 4.3 slice, points R labels "fails full 204" | 43 of 67 | 0 / 43 (vignette's 22 restarts) | 14 / 43 at 150 restarts |
| Fig 4.1B slice, points R labels "Evans gap" | 29 of 31 | 0 / 29 (vignette's 6 restarts) | 29 / 29 at 100 restarts |
| Points just inside the UC boundary (one per benchmark gap) | 26 | 6 / 26 (default 25 restarts) | 10 / 26 at 200 restarts |

On three of the Fig 4.3 points I diagnosed, `uc_exact_st_check()` returns `ok = TRUE` at the solver's (a0, a1, b0, b1). So the failure is entirely in the outer search: the feasible set sits on or very near the edges of the search box (search coordinates 0 or 1). Of the near-boundary points whose witnesses verified cleanly, 11 are still rejected at 200 restarts: `p_diag, g159, g189, g266, g359, g441, g515, g855, g916, g961, g976`.

**Why it matters:** each benchmark claim that "the full 204 cuts catch the gap" rests on this search failing to find a witness. The claims happen to be true (independent solver), but the method can't establish them, and it fails exactly where the benchmark is aimed (sparse p, near faces and the boundary). The "0 false rejections" claim was tested only on `uc_sample_true()` draws, which sit well inside the model because the kernel is `runif`.

**Suggested fixes:**
1. Return three outcomes instead of a logical: `member` (witness verified), `non_member` (certified by Evans, cross-ratio, k159 or a global method), or `unknown` (no witness within the search budget). Report the budget alongside every non-certified negative.
2. Add a certified decision procedure. The McCormick spatial branch-and-bound described in method item 4 settled all 643 Evans-passing draws, every slice point and every final boundary point, usually in 1–300 nodes and at most about 4,700. A few intermediate bisection points, which were extremely close to the boundary, hit the 6,000-node limit. A natural R version would branch on β (or α), solve the exact LP in (α, q) at each node, and prune with McCormick or Lipschitz bounds (the L1 transport residual is 1-Lipschitz in β under the L1 norm).
3. Short of that, make the search aware of faces: try all box faces (subsets of coordinates fixed at 0 or 1), not just the 16 corners and the centre, and polish Nelder–Mead endpoints with alternating exact LPs (fix β and solve α, then fix α and solve β).
4. Re-word the vignette and README: "exact" applies to the Lean equivalences and to the (s,t) step, not to the 4D search.

### P2. Fig 4.1A is wrong, and the statement it supports is false

**Where:** Rmd:88 and Rmd:95–128.

**Evidence:**
- The text defines p110 = (1 − ε − 0.05) − x − y. With ε = 0 that is 0.95 − x − y, but the code, the polygon, the curve and the panel title all use 0.90 − x − y. Every point drawn therefore has cells summing to 0.95, not 1.
- So `anti_45_45` at (0.45, 0.45) lies off the drawn curve: 0.05·0.45 = 0.0225, against (0.90 − 0.9)·0.45 = 0. On the corrected curve it fits exactly.
- "Evans Theorem 4.2 holds on the entire simplex triangle" is false. On the corrected ε = 0 face, 3,512 of 4,656 grid points (step 0.01) fail Evans 4.2. On this face Evans reduces to √p001 + √p010 ≤ 1 for ξ = 0 and √p101 + √p110 ≤ 1 for ξ = 1. For example, (x, y) = (0.80, 0.05) fails, because √0.05 + √0.80 ≈ 1.118.

**Suggested fix:** replace 0.90 with 0.95 in the polygon, the curve (`x = (0.95 − y) y / (0.05 + y)`), the midpoint example and the title. Shade the real Evans region (with `uc_evans_bounds()` or the two square-root conditions above) instead of the whole triangle, and correct the sentence at Rmd:88.

### P3. The "non-convex crescent" in Fig 4.1B is mostly a search artifact

**Where:** Rmd:89 and Rmd:131–146 (`n_restarts = 6L`).

**Evidence:** of the 31 grid points shaded "Evans 4.2 gap (non-UC)", 29 are UC (independent solver), and R itself accepts all 29 with 100 restarts. Only 2 points are genuine gaps. Non-convexity of the UC region within this slice has not been shown.

**Suggested fix:** classify the slice with a certified method (P1), or with many more restarts and the middle class labelled "no witness found". Remove the "curved, non-convex crescent" wording unless the corrected figure supports it.

### P4. The pink zone in Fig 4.3 is mostly a search artifact

**Where:** Rmd:281–319 (`n_restarts = 22L`).

**Evidence:** of 67 points shaded "Passes uc_k159_poly, fails full", 43 are UC. 42 of the 43 witnesses verify to below 1e-9 in R's transport LP; the last verifies to 5e-8. R accepts only 14 of the 43 even at 150 restarts. These points lie on the face p100 = p111 = 0, which is where the 4D search is weakest. The dark-red zone (refuted by `uc_k159_poly`) and the hyperbola itself are correct.

**Suggested fix:** as for P3. Of the 225 grid points, only 24 are genuinely between the k159 polynomial and the full model.

### P5. One "sharp" ATE bound in Fig 6.2 is too narrow

**Where:** Rmd:572–585 (draw 12, `grid_n = 17L`, `n_restarts = 20L`); `uc_ate_bounds()` at `R/uc_binary_exact.R:764`.

**Evidence:** R reports [−0.2851, 0.6315] for draw 12. The certified upper bound is in [0.6349, 0.6351]. `uc_ate_feasible(p, δ)` for δ ∈ {0.632, 0.633, 0.634} returns `FALSE` with 20 restarts and `TRUE` with 200. The other cases in the figure match the certified values.

**Why it matters:** the ATE intervals R reports are inner approximations (each feasible δ is witnessed), so they can be too narrow. The `disconnected` flag (`:809`) is set by any infeasible grid point between two feasible ones, so a search failure can make an interval look disconnected. Grid-plus-bisection refinement can also miss isolated pieces of a genuinely disconnected set.

**Suggested fix:** call these "inner bounds" unless certified. Compute certified outer brackets by maximizing and minimizing the ATE (linear in β) by branch-and-bound over the McCormick relaxation, with incumbents from the exact LP obtained by fixing α (a few hundred to two thousand nodes per side here). Only report `disconnected = TRUE` when the gap points are certified infeasible.

### P6. The Fig 4.5B / §5.2 counts are hard-coded, don't reproduce, and contradict each other

**Where:** Rmd:448 (`caught <- rev(c(0, 4, 13, 21, 23, 25, 26))`) and Rmd:489–493.

**Evidence:** recomputed with the shipped module (default settings):

| Family | Vignette | Module |
|---|---|---|
| Orbit 1 (Evans) | 0 | 0 |
| `uc_k159_poly` | 4 | 4 |
| Orbit 1 + Orbit 24 | 13 | 13 |
| Orbit 1 + Orbit 7 | 21 | **20** |
| 104 decoupled | 23 | 23 |
| 104 + Orbit 24 (106) | 25 ("missed only g741") | **23** (misses `g300`, `g741` and one other) |
| 126 relaxation | 25 (misses `g300`) | 25 |
| full 204 | 26 | 26 |

The vignette's two claims can't both hold. The 106 cuts are a subset of the 126 cuts, so if `g300` passes the 126 cuts, as Rmd:492 says, it must also pass the 106. The numbers seem to come from older scripts (`R/46`) using a different search configuration.

Separately, the relaxation modes are not pure cut-subset relaxations. `uc_membership_check()` applies the k159 certificate in every mode and the cross-ratio certificate in `relaxation_126` (`R/uc_binary_exact.R:483–495`). The k159 certificate relies on Orbit-7 cuts, so an "Orbit 1 + Orbit 24" count computed this way includes catches that need Orbit 7.

**Suggested fix:** compute the counts in the vignette instead of hard-coding them. Apply each certificate only when the cut family contains the orbits its proof uses, or report pure cut-subset results separately. Once P1 is fixed, use certified relaxation tests. Remove "missed only g741" and fix the 106-cut count.

### P7. The benchmark is a heuristic subset, not every gap among the 1,000 draws

**Where:** Rmd:323–330 and Rmd:487–493; "26/26 (100%)" in Fig 4.5B.

**Evidence:** among the 643 Evans-passing draws, the independent solver finds 29 non-UC draws, not 24. The five missed by the Alt-LP screen are `g14, g710, g754, g838, g848`, and R full mode also rejects all five. They have cell masses near zero (smallest cell 3e-17 to 2e-8), which is presumably why an Alt-LP residual above 1e-4 didn't flag them.

**Suggested fix:** describe the benchmark as "the gaps flagged by the Alt-LP screen", and report the true number of gaps (29 draws plus 2 hand-built cases), or add the five to the benchmark. Then "100% detection" is measured against a set the screening heuristic didn't choose.

### P8. Wrong orbit sizes and D0 values in the text

**Where:** Rmd:72 ("Orbit 1 (16 cuts) … 8 facets per ξ"), Rmd:489 ("Orbit 1 (16 cuts)"), Rmd:166 ("Orbit 24 (D0 = ±4)").

**Evidence:** Orbit 1 has **8** cuts, the 8 single-cell inequalities p(ξ,y,z) ≤ P(Z(ξ)=z) P(Y(ξ)=y), i.e. 4 per ξ. Orbit 24 has 2 cuts, both with D0 = +4. The two cuts with D0 = −4 make up Orbit 6.

**Suggested fix:** correct the three passages. The `table(cuts$D0)` chunk already prints the right values.

### P9. Lean statements, and the vignette's description of them, claim more than is proved

**Evidence and fixes:**
1. **`orbit24_incomplete_for_UC`** (`BinaryCubeAlgebraic.lean:521`) states `∃ p, EvansTheorem42 p ∧ ¬ InUCModel p`, word for word the same content as `evansTheorem42_incomplete_for_UC`. Its docstring and the README describe it as proving that {Orbit 1, Orbit 24} is incomplete. The Orbit-24 part lives in `pK159_passes_evans_and_orbit24` (`:468`), whose Evans constants `a`, `b` are literals that the statement never ties to the witness α, β. They do match numerically.
   *Fix:* state it as `∃ p ∈ Δ, (∃ α ∈ Δ, ∃ β ∈ Δ, [all 8 Orbit-1 cuts at (α, β)] ∧ [both Orbit-24 cuts at (α, β)]) ∧ ¬ InUCModel p`, expressing the Orbit-1 cuts through the marginals of α and β, or through their explicit (U₀, U₁) pairs.
2. **`exists_decoupled_st_iff` / `exists_decoupled_st_eliminated_iff`** (`BinaryCubeElimination.lean:59`, `:85`) are general facts about abstract bound families. Nothing in Lean shows that the 104 cuts have this separable form; I verified that numerically. The vignette (Rmd:55) cites the lemma as if it established this.
   *Fix:* either list the 104 (U₀, U₁) pairs in Lean and prove that each one's s- or t-coefficient is identically zero (a finite check), or reword the vignette and docstring to say the separability is computed in R.
3. **The 204-facet / 24-orbit reduction** comes from `rcdd`, not Lean, but Rmd:33–35 presents all five steps as "formally proved". The Lean results use all 256 cuts, which is logically fine.
   *Fix:* reword. Optionally, certify the reduction in Lean: each of the 52 non-facet cuts is a nonnegative combination of facet cuts and the simplex constraints, which can be checked with `linarith` from LP dual certificates.
4. **The (s,t) step:** step 4 (Rmd:52) attributes the s-elimination "analytically via quadratic interval intersections" to the reduction chain. It is implemented only in R (`uc_exact_st_check`), and the outer existential over (a0, a1, b0, b1) has no closed form at all. "Division-free" describes the Lean statement; the R code divides.
   *Fix:* reword.

### P10. Minor issues

- `R/uc_binary_exact.R:524` (and `:695`): `margin = min(-1e-6, r$margin)` floors every failed evaluation at −1e-6. The reported `margin` therefore carries almost no information, and the Nelder–Mead objective has flat plateaus. Return `r$margin` and handle the sign separately.
- Fig 4.5A (Rmd:415–435): the "Closed-form IIS (p-only rules): 0 vars" bar presents necessary conditions as the last step of an exact reduction. `O(d^{2^22})` is a loose rendering of CAD complexity (doubly exponential in the number of variables). Recommend relabelling the bar as "necessary conditions only" and stating the complexity qualitatively.
- `BinaryCubeElimination.lean:10` cites `exists_mem_Icc_forall_iff`, which doesn't exist (the lemma is `exists_Icc_bounds_iff`).
- `BinaryCube.lean:37` attributes the condition to "Proposition 3.1 / Theorem 4.2". In Evans (2012), Prop 3.1 is about the IV model; the UC condition comes from Thm 4.2 / Cor 4.3 (§5).
- `tests/test_uc_binary_exact.R:42–45` and `:47–49` assert non-membership through the heuristic search. They pass, and the independent solver agrees, but they test that the search fails, not that non-membership is certified. Once P1 is fixed, assert the certified status instead.
- Rmd:529: the claim that narrowing comes "from Orbits 7, 14, and 24" is asserted, not demonstrated. Narrowing itself is confirmed for draw 3, but no orbit-attribution analysis was run.

---

## Limits of the independent checks

- The independent solver runs in floating point (HiGHS LP tolerances), not exact rational arithmetic. A box is discarded only when the relaxation needs an L1 residual above 1e-7, so "not UC" verdicts hold up to LP accuracy. Every "UC" verdict comes with a witness that I re-checked with R's `uc_verify_witness()`.
- Of the 26 near-boundary points (P1), 6 witnesses verified only to about 3e-8 to 8e-8. They are treated as inconclusive and are excluded from the "still rejected at 200 restarts" list.
- The near-boundary points were built by bisecting from each gap toward the uniform distribution. For 6 gaps (`g218, g511, g664, g714, g741, g795`), the bisection stopped early because the solver hit its node limit, so those points lie farther inside the model.
- The 2D slices were checked only at the vignette's own grid points.

## Reproduction

The check scripts are kept outside the repository, in the session scratchpad:
- `mccormick.py`: the independent membership solver
- `ate_bnb.py`: the certified ATE brackets
- `chk_cuts.R`: the cut enumeration and redundancy LPs
- `chk_misc.R`, `chk_mono.R`, `chk_figs.R`: the figure, count and Evans checks
- `boundary.py`, `bnd.R`: the near-boundary test

They can be added to the repository (for example under `review/`) on request. Each takes the benchmark distributions as a CSV generated from the same seeds as the vignette (`set.seed(999)` Dirichlet(0.12) draws; `uc_sample_true(15, 0.3, seed = 7)`).
