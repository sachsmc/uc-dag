# Response to Independent Review 1

- **In response to:** `independent-review-1.md` (reviewing commit `61b8fa2` on `master`)
- **Date:** 2026-11-28
- **Status:** Response and remediation plan (no code changes applied yet)

---

## Overall Assessment

We reviewed every item in `independent-review-1.md` against `UCConstraints/`, `R/uc_binary_exact.R`, `tests/test_uc_binary_exact.R`, `vignettes/uc_binary_characterization.Rmd`, and `rcdd` orbit outputs. **Every substantive critique in the review is accurate.**

In particular, the Lean 4 formalization, the `204`-cut / `24`-orbit / `104`-decoupled reduction, `uc_evans_bounds()`, `uc_evans_ate_bounds()`, `uc_exact_st_check()`, all `"in UC"` witnesses, and all non-membership verdicts on the `26` reported gaps hold cleanly. The root weakness lies in the R outer search (`Nelder–Mead` over 4D/3D boxes), where failed witness searches were presented as certified non-membership, distorting Figures 4.1B, 4.3, and 6.2, alongside a bug in Fig 4.1A (`0.90` vs `0.95`), hard-coded/contradictory counts in Fig 4.5B / §5.2, minor orbit-size/sign errors, and overstated Lean-vs.-R attribution in the vignette.

---

## Point-by-Point Response & Proposed Fixes

### P1. "Not in UC" from the R membership check is not a certificate

- **Response:** **Agree.** In `R/uc_binary_exact.R` (`:547–566` and `:718–738`), membership (`in_uc = TRUE`) is certified by an explicit witness checked via `uc_verify_witness()`, and non-membership is certified when caught by `uc_evans_bounds()`, `uc_antidiag_cross_ratio_check()`, or `uc_k159_poly_check()`. However, when those fast certificates pass and Nelder–Mead fails to find a witness within `n_restarts`, returning `in_uc = FALSE` conflates search failure with certified infeasibility—especially on boundary/face instances (confirmed by the reviewer's `29/31` false negatives on Fig 4.1B at `6` restarts and `43/67` on Fig 4.3 at `22` restarts).
- **Proposed Fixes:**
  1. **Add a certified global solver in R:** Implement spatial branch-and-bound in `R/uc_binary_exact.R` (branching on $\beta$ or $\alpha$, solving exact LP transport / McCormick-envelope relaxations via `lpSolve`, pruning via L1 residual lower bounds, and verifying primal incumbents by exact LP when fixing $\alpha$ or $\beta$).
  2. **Three-valued status:** Return `status %in% c("member", "non_member", "unknown")` (plus `in_uc` mapped cleanly or deprecated in favor of `status`, and recording node/restart budgets whenever `status == "unknown"`).
  3. **Stronger primal heuristic for preprocessing:** Enumerate box faces (not only 16 corners + center) and polish endpoints with alternating exact LPs before invoking branch-and-bound.
  4. **Terminology cleanup:** Restrict `"exact"` in the vignette and README to the Lean equivalences, the $(s, t)$ elimination step, and the branch-and-bound procedure (up to LP tolerance), never the Nelder–Mead heuristic.

### P2. Fig 4.1A is wrong, and the statement it supports is false

- **Response:** **Agree — confirmed bug.** `Rmd:86` specifies $p_{110} = (1 - \varepsilon - 0.05) - x - y$ (so $0.95 - x - y$ at $\varepsilon = 0$), whereas `Rmd:98–128` used `0.90 - x - y`, leaving total mass `0.95` and placing `anti_45_45` off the curve. Additionally, on the corrected $0.95$ triangle, Evans Theorem 4.2 reduces to $\sqrt{p_{001}} + \sqrt{p_{010}} \le 1$ and $\sqrt{p_{101}} + \sqrt{p_{110}} \le 1$, so it fails near corners such as $(0.80, 0.05)$ rather than holding on the entire triangle.
- **Proposed Fix:** Replace `0.90` with `0.95` throughout Fig 4.1A (polygon, curve `x = (0.95 - y)*y / (0.05 + y)`, midpoint example, and title), compute and shade the true Evans 4.2 feasible region (`uc_evans_bounds()`), and rewrite `Rmd:88` accurately.

### P3. The "non-convex crescent" in Fig 4.1B is mostly a search artifact

- **Response:** **Agree.** At `n_restarts = 6L`, `29` of the `31` points shaded `"Evans 4.2 gap (non-UC)"` are actually UC-realizable, leaving only `2` genuine gap points on the $\varepsilon = 0.08$ grid.
- **Proposed Fix:** Reclassify the Fig 4.1B slice using the certified branch-and-bound solver (or evaluate a thinner slice such as $\varepsilon = 0.02$ / finer zoom around the boundary where genuine non-convexity is certified), and update the surrounding text to match what is truly certified.

### P4. The pink zone in Fig 4.3 is mostly a search artifact

- **Response:** **Agree.** At `n_restarts = 22L`, `43` of the `67` points shaded `"Passes uc_k159_poly, fails full"` are actually UC-realizable with witnesses on faces $p_{100} = p_{111} = 0$.
- **Proposed Fix:** Recompute Fig 4.3 with the certified branch-and-bound solver so the transition zone reflects only the `~24` genuine gaps between `uc_k159_poly` and the full 204-cut model (labeling any unresolved points `"unknown"`).

### P5. One "sharp" ATE bound in Fig 6.2 is too narrow, and `disconnected` can false-fire

- **Response:** **Agree.** `uc_ate_bounds()` currently computes *inner* (witnessed) intervals; on draw 12 (`grid_n = 17L`, `n_restarts = 20L`), it stopped at `0.6315` while the certified upper bound is `~0.6350`. Likewise, `disconnected = TRUE` can be triggered by a single missed interior grid point.
- **Proposed Fix:**
  1. Add a **certified outer ATE bracket** in `R/uc_binary_exact.R` by maximizing and minimizing $\text{ATE} = \beta_{01} - \beta_{10}$ via spatial branch-and-bound over the McCormick relaxation, paired with exact primal incumbents.
  2. Return both `uc_inner` and `uc_outer` (or certified brackets `[lo_outer, lo_inner]` and `[hi_inner, hi_outer]`), clearly labeled as inner/outer bounds.
  3. Set `disconnected = TRUE` only when an interior $\delta$ is *certified* infeasible.

### P6. The Fig 4.5B / §5.2 counts are hard-coded, don't reproduce, and contradict each other

- **Response:** **Agree — confirmed.**
  1. The hard-coded vector `c(0, 4, 13, 21, 23, 25, 26)` (`Rmd:448`) and the prose (`:489–493`) came from earlier exploratory scripts (`R/46`) and do not match `uc_binary_exact.R` (`20` on `O1+O7` and `23` on `104+O24`). Moreover, `106` cuts $\subset$ `126` cuts, so claiming `104+O24` catches `25/26` ("missed only `g741`") contradicts `g300` passing `126` cuts.
  2. `uc_membership_check()` currently runs `uc_k159_poly_check()` in all modes and `uc_antidiag_cross_ratio_check()` in `relaxation_126`, leaking Orbit-7 and Orbit-24 constraints into relaxations that omit those orbits.
- **Proposed Fix:**
  1. Gate fast certificates strictly by whether the active cut set contains the orbits used in their Lean proof (and add a pure `cut_rows` option with no side certificates).
  2. Compute all Fig 4.5B and §5.2 counts dynamically in R using the certified solver over pure orbit subsets, removing hard-coded vectors and the contradictory `"missed only g741"` text.

### P7. The benchmark is a heuristic subset, not every gap among the 1,000 draws

- **Response:** **Agree.** Screening the `643` Evans-passing draws (`set.seed(999)`) with `Alt-LP > 1e-4` missed `5` small-cell non-UC draws (`g14, g710, g754, g838, g848`), leaving `29` Dirichlet gaps (`+ 2` hand-built = `31` total).
- **Proposed Fix:** Screen all `643` Evans-passing draws with the certified branch-and-bound solver so the benchmark covers the complete `31`-gap set (`29` Dirichlet draws + `anti_40_50` + `p_diag`), and state the exact screening/certification procedure in §4.4.

### P8. Wrong orbit sizes and `D0` values in text

- **Response:** **Agree — verified directly via `uc_build_cuts()`.**
  - Orbit `1` has **`8` cuts** (`4` per $\xi$), not `16` (`8` per $\xi$).
  - Orbit `24` has `2` cuts, **both with $D_0 = +4$**; the `2` cuts with $D_0 = -4$ constitute Orbit `6`.
- **Proposed Fix:** Correct `Rmd:72`, `Rmd:489`, and `Rmd:166`.

### P9. Lean statements, and the vignette's description of them, claim more than is proved

- **Response:** **Agree on all four points:**
  1. **`orbit24_incomplete_for_UC` (`BinaryCubeAlgebraic.lean:521`):** Currently has the exact same type as `evansTheorem42_incomplete_for_UC`, while the Orbit-24 satisfaction is in `pK159_passes_evans_and_orbit24` (`:468`) with literal constants not syntactically linked to `α, β`.
     - *Proposed Fix:* Restate and prove `orbit24_incomplete_for_UC` directly as `∃ p ∈ stdSimplex ℝ (Bool × Bool × Bool), (∃ α ∈ stdSimplex ℝ (RespZ Bool Bool), ∃ β ∈ stdSimplex ℝ (RespY Bool Bool), [all 8 Orbit-1 cuts at (α, β)] ∧ [both Orbit-24 cuts at (α, β)]) ∧ ¬ InUCModel p`.
  2. **104 decoupled cuts (`BinaryCubeElimination.lean:59, 85`; `Rmd:55`):** `exists_decoupled_st_iff` and `exists_decoupled_st_eliminated_iff` are abstract lemmas; Lean instantiates them on Orbit 1 + 4 cuts of Orbit 7 (`uc_orbit1_orbit7_4d_necessary`), while the `104`-cut partition across `9` orbits was verified in R.
     - *Proposed Fix:* Clarify this distinction in `BinaryCubeElimination.lean` docstrings and `Rmd:55` (and optionally add a finite Lean theorem verifying the `104` `(U₀, U₁)` pairs directly).
  3. **`204`-facet / `24`-orbit compression (`Rmd:33–35`):** Computed by `rcdd::scdd` in R, whereas Lean proves the `256`-cut equivalence (`binary_UC_iff_cuts`).
     - *Proposed Fix:* Reword §2 to state clearly that Lean proves the `256`-cut equivalence and `rcdd` eliminates the `52` redundant cuts and computes the `24` symmetry orbits (optionally, certify the `52` redundant cuts in Lean from LP dual certificates).
  4. **The $(s, t)$ elimination step (`Rmd:52`):** Lean proves `binary_UC_iff_5d_t_eliminated` (division-free $t$-elimination), whereas quadratic interval elimination of $s$ (`uc_exact_st_check()`) and the outer 4D search live in R, and `(a₀, a₁, b₀, b₁)` has no closed form.
     - *Proposed Fix:* Reword §2 Step 4 to attribute `binary_UC_iff_5d_t_eliminated` to Lean and `uc_exact_st_check()` / outer search to R.

### P10. Minor issues

- **Response:** **Agree with all six items:**
  1. `R/uc_binary_exact.R:524, :695`: Remove the `min(-1e-6, r$margin)` floor so `r$margin` is returned directly without flat Nelder–Mead plateaus.
  2. Fig 4.5A (`Rmd:415–435`): Relabel `"Closed-form IIS (0 vars)"` as `"Closed-form IIS (necessary only)"` and describe naive CAD complexity qualitatively (doubly exponential in `22` variables) instead of writing $O(d^{2^{22}})$.
  3. `BinaryCubeElimination.lean:10`: Fix `exists_mem_Icc_forall_iff` $\to$ `exists_Icc_bounds_iff`.
  4. `BinaryCube.lean:37`: Fix attribution (`Theorem 4.2 / Corollary 4.3 (§5)` in Evans 2012, removing `Proposition 3.1`).
  5. `tests/test_uc_binary_exact.R`: Assert certified `"non_member"` status once the certified branch-and-bound solver is in place.
  6. `Rmd:529`: Remove the unverified attribution `"from Orbits 7, 14, and 24"` on draw 3 (or run and report an actual orbit-attribution ablation on draw 3).

---

## Execution Order (Pending Approval)

1. **R certified solver & test updates (P1, P5, P6, P7, P10.1, P10.5):** Add McCormick spatial branch-and-bound (`uc_membership_bnb`, `uc_ate_bounds_certified`) to `R/uc_binary_exact.R`, enforce pure cut-subset relaxation modes, remove `-1e-6` margin flooring, and update `tests/test_uc_binary_exact.R`.
2. **Lean precision fixes (P9.1, P10.3, P10.4):** Strengthen `orbit24_incomplete_for_UC` in `BinaryCubeAlgebraic.lean`, fix docstrings in `BinaryCube.lean` and `BinaryCubeElimination.lean`, and re-run `lake build UCConstraints UCConstraints.Test.Smoke`.
3. **Vignette & README fixes (P2, P3, P4, P6, P7, P8, P9.2–4, P10.2, P10.6):** Fix Fig 4.1A (`0.95` + real Evans region), recompute Figs 4.1B, 4.3, 4.4/§4.4 (`31`-gap certified benchmark), 4.5, and 6.2 with the certified solver, correct orbit sizes/`D0`/Lean-vs-R attribution prose, and re-render `vignettes/uc_binary_characterization.html`.
