# uc-dag-hermes

Characterization of the marginal constraints on $(X, Y, Z)$ implied by the **Unrelated Confounding (UC)** DAG (Evans 2012, arXiv:1209.2978, Figure 3):

$$U_1 \to X,\quad U_1 \to Z,\quad U_2 \to X,\quad U_2 \to Y,\quad X \to Z,\quad X \to Y,\qquad U_1 \perp\!\!\!\perp U_2.$$

It has two parts: exact equivalences proved in Lean 4, and an R module that decides membership of a binary distribution and bounds the ATE with a certified branch-and-bound.

## Structure

The repository has three top-level parts: `lean/` (the Lake project), `r-pkg/` (the R code, tests and vignette) and `review/` (independent reviews and cross-checks).

- **`lean/UCConstraints/` (Lean 4 + Mathlib v4.31.0):** `sorry`-free proofs using only the standard axioms (`[propext, Classical.choice, Quot.sound]`).
  - `FiniteProb.lean`: finite simplex pushforwards and product distributions.
  - `BilinearReduction.lean`: `inUCModel_iff_inUCBilinear` for arbitrary finite `(ValX, ValY, ValZ)`.
  - `BinaryCuts.lean`: `transport_exists_iff_cuts` and `binary_UC_iff_cuts` (`ValX = Bool`, all 256 cuts).
  - `BinaryCube.lean`: equivalence of the Evans (2012) Thm 4.2 condition with the single-cell bounds, the `Orbit 24` bound, the anti-diagonal `ab = cd` cross-ratio law, incompleteness of Evans 4.2 (`p4050`), and non-convexity (`ucModel_not_convex`).
  - `BinaryCubeAlgebraic.lean`:
    - the `(a₀, a₁, b₀, b₁, s, t)` reparameterization;
    - the decoupled Orbit-7 cuts;
    - the polynomial inequality `uc_k159_poly`;
    - `orbit24_incomplete_for_UC`: `pK159` and one `(α, β)` satisfy all 8 Orbit-1 and both Orbit-24 cuts, yet `pK159` is not UC;
    - `uc_d175_cuts`.
  - `BinaryCubeElimination.lean`: 1D Fourier–Motzkin elimination, the division-free `t`-eliminated characterization `binary_UC_iff_5d_t_eliminated`, `uc_singleton_cut`, and `uc_orbit1_orbit7_4d_necessary`.
  - `BinaryCubeATE.lean`: the ATE equivalence from measurable models to cuts (`inUCModelATE_iff_4d_t_eliminated`), the disconnected two-point identified set on `p4545` (`p4545_ate_iff`), and strict tightness over Evans 4.2 (`uc_ate_strictly_tighter_than_evans`).
- **Not formalized in Lean (computed in R):** the reduction from 256 to 204 facet cuts and the 24 symmetry orbits (`rcdd`, exact rational arithmetic, cross-checked by LP); the fact that each of the 104 cuts in the 9 decoupled orbits is free of `s` or of `t`; the elimination of `s` for fixed `(a₀, a₁, b₀, b₁)`; and the outer existential over `(a₀, a₁, b₀, b₁)`, which has no closed form.
- **`r-pkg/R/uc_binary_exact.R`:** standalone R module.
  - `uc_build_cuts()`: the 204-cut facet enumeration and orbits.
  - The fast certificates: Evans 4.2, cross-ratio and `uc_k159_poly`.
  - `uc_exact_st_check()`: exact `(s, t)` elimination for fixed `(a₀, a₁, b₀, b₁)`.
  - **`uc_certify()`**: a certified decision procedure (spatial branch-and-bound with McCormick envelopes). It returns `member` (with a verified witness), `non_member` (with a lower bound on the L1 distance to the model), or `unknown` when the budget runs out. It works in floating point by default; `exact = TRUE` makes non-membership rigorous in rational arithmetic.
  - `uc_membership_check()`: the user-facing check; it runs the certificates, a heuristic witness search, then `uc_certify()`. If that returns `unknown`, it retries once in exact mode with a 1e-11 pruning threshold. Relaxation modes report `passes` / `fails` / `unknown`. Witnesses are verified a posteriori, from an explicit transport plan or the cut violations computed directly, never from an LP's reported objective.
  - The ATE functions: `uc_evans_ate_bounds()`, `uc_ate_feasible()`, `uc_ate_bracket()` (a witnessed inner bound and a certified outer bound), `uc_ate_gap_certify()` and `uc_ate_bounds()` (inner and outer bounds plus certified gaps).
- **`r-pkg/R/certify_benchmarks.R`:** computes every certified result the vignette uses and caches them in `r-pkg/vignettes/cache/uc_benchmarks.rds`. This covers the benchmark gaps, the slices, the specificity sets, the relaxation counts and the ATE.
- **`r-pkg/tests/`:** `test_uc_binary_exact.R` is the fast suite (under 1 min). `test_uc_certified_slow.R` runs the regressions against `review/independent/reference/` (set `UC_SLOW_TESTS=1`).
- **`review/`:** the independent reviews, the response, and the independent cross-check scripts with their reference outputs (`review/independent/`).
- **`r-pkg/R/01`–`r-pkg/R/47`:** exploratory history; their membership and coverage conclusions are superseded (see `r-pkg/R/EXPLORATORY.md`).
- **`r-pkg/vignettes/uc_binary_characterization.Rmd`:** the mathematical summary and reproducible examples (it reads the cache; set `UC_RECOMPUTE=1` to recompute).

Specificity, i.e. how often true UC distributions are rejected, is measured on five test sets in the vignette (§4.4, §5.3). The certified procedure never reports `non_member` for a true UC distribution; the heuristic search alone misses some boundary and face cases.

## Quick Verification

```bash
# Verify Lean 4 proofs & axioms
cd lean && lake build UCConstraints UCConstraints.Test.Smoke && cd ..

# Fast R tests (run from r-pkg/)
cd r-pkg && Rscript tests/test_uc_binary_exact.R

# Slow regression tests against the independent reference results
UC_SLOW_TESTS=1 Rscript tests/test_uc_certified_slow.R

# Recompute the certified benchmark cache, then render the vignette
Rscript R/certify_benchmarks.R
Rscript -e "rmarkdown::render('vignettes/uc_binary_characterization.Rmd')"
```
