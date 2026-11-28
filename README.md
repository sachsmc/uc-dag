# uc-dag-hermes

Exact characterization of the marginal constraints on $(X, Y, Z)$ implied by the **Unrelated Confounding (UC)** DAG (Evans 2012, arXiv:1209.2978, Figure 3):

$$U_1 \to X,\quad U_1 \to Z,\quad U_2 \to X,\quad U_2 \to Y,\quad X \to Z,\quad X \to Y,\qquad U_1 \perp\!\!\!\perp U_2.$$

## Structure

- **`UCConstraints/` (Lean 4 + Mathlib v4.31.0):** `sorry`-free formal proofs using only standard axioms (`[propext, Classical.choice, Quot.sound]`):
  - `FiniteProb.lean`: finite simplex pushforwards and product distributions.
  - `BilinearReduction.lean`: `inUCModel_iff_inUCBilinear` for arbitrary finite `(ValX, ValY, ValZ)`.
  - `BinaryCuts.lean`: `transport_exists_iff_cuts` and `binary_UC_iff_cuts` (`ValX = Bool`).
  - `BinaryCube.lean`: Evans Theorem 4.2 equivalence, `Orbit 24` bound, anti-diagonal `ab = cd` cross-ratio law, incompleteness of Evans 4.2 (`p4050`), and non-convexity (`ucModel_not_convex`).
  - `BinaryCubeAlgebraic.lean`: `(a₀, a₁, b₀, b₁, s, t)` reparameterization, decoupled Orbit-7 cuts, closed-form polynomial inequality `uc_k159_poly`, strict incompleteness of `{Orbit 1, Orbit 24}` (`pK159`), and `uc_d175_cuts`.
  - `BinaryCubeElimination.lean`: general 1D Fourier–Motzkin elimination, division-free `5`-variable characterization `binary_UC_iff_5d_t_eliminated`, `uc_singleton_cut`, and `uc_orbit1_orbit7_4d_necessary`.
  - `BinaryCubeATE.lean`: exact measurable-to-cuts ATE equivalence (`inUCModelATE_iff_4d_t_eliminated`), disconnected two-point identification on `p4545` (`p4545_ate_iff`), and strict tightness over Evans Theorem 4.2 (`uc_ate_strictly_tighter_than_evans`).
- **`R/uc_binary_exact.R`:** Standalone R module implementing the exact `204`-cut facet enumeration (`rcdd`), `24`-orbit symmetry reduction, closed-form Evans 4.2 / cross-ratio / `uc_k159_poly` certificates, exact algebraic `(s, t)` quantifier elimination, 4D membership solver (`uc_membership_check`), exact LP transport witness verification (`uc_verify_witness`), and sharp ATE bounds (`uc_evans_ate_bounds`, `uc_ate_feasible`, `uc_ate_bounds`).
- **`tests/test_uc_binary_exact.R`:** Automated verification suite covering exact facets, witnesses, non-convexity, hard benchmark gaps, and zero false rejections on sparse UC draws.
- **`vignettes/uc_binary_characterization.Rmd`:** Full mathematical summary and reproducible examples.

## Quick Verification

```bash
# Verify Lean 4 proofs & axioms
lake build UCConstraints UCConstraints.Test.Smoke

# Run standalone R tests
Rscript tests/test_uc_binary_exact.R

# Render vignette
Rscript -e "rmarkdown::render('vignettes/uc_binary_characterization.Rmd')"
```
