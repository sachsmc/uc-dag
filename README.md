# uc-dag-hermes

Characterization of the marginal constraints on $(X, Y, Z)$ implied by the **Unrelated Confounding (UC)** DAG (Evans 2012, arXiv:1209.2978, Figure 3):

$$U_1 \to X,\quad U_1 \to Z,\quad U_2 \to X,\quad U_2 \to Y,\quad X \to Z,\quad X \to Y,\qquad U_1 \perp\!\!\!\perp U_2.$$

It has two parts. Exact equivalences are proved in Lean 4 and published as a literate website. The R package `ucbinary` decides membership of a binary distribution and bounds the ATE with a certified branch-and-bound.

## Website

The project website is <https://sachsmc.github.io/uc-dag/>. Its overview page is generated from this README; it links the two documentation sites, which share one design with a light, dark or automatic colour mode:

- **R package** (<https://sachsmc.github.io/uc-dag/r/>): the pkgdown site of `ucbinary`, with the function reference and the vignettes.
- **Lean book** (<https://sachsmc.github.io/uc-dag/lean/>): the Lean development as a literate book, with an API reference.

## Structure

The repository has four parts:

| Directory | Contents |
|---|---|
| [`lean/`](lean) | The Lean 4 project `UCConstraints`, written as a literate book with a website. See [`lean/README.md`](lean/README.md). |
| [`r-pkg/`](r-pkg) | The R package `ucbinary`: certified membership checks and ATE bounds, with vignettes. See [`r-pkg/README.md`](r-pkg/README.md). |
| [`review/`](review) | The independent reviews, implementation notes, and the independent cross-check scripts with their reference outputs (`review/independent/`). |
| [`site/`](site) | The shared website design (`site/theme/`) and the script that assembles the website. See [`site/README.md`](site/README.md). |

### Lean: `lean/` (Lean 4 + Mathlib v4.31.0)

The proofs are `sorry`-free and use only the standard axioms (`[propext, Classical.choice, Quot.sound]`). The sources read as a book: start with `UCConstraints/Guide.lean`, then read the chapters in order:

1. `FiniteProb.lean`: finite simplex pushforwards and product distributions.
2. `BilinearReduction.lean`: `inUCModel_iff_inUCBilinear`, for arbitrary finite `(ValX, ValY, ValZ)`.
3. `BinaryCuts.lean`: `transport_exists_iff_cuts` and `binary_UC_iff_cuts` (`ValX = Bool`, all 256 cuts). This binary characterization is the same statement as Theorem 2 of Sihag, Patra and Pan (2026, arXiv:2612.00261), an independent, informal derivation (see [Related work](#related-work)).
4. `BinaryCube.lean`: the Evans (2012) Thm 4.2 condition is equivalent to the single-cell bounds. Also the `Orbit 24` bound, the anti-diagonal `ab = cd` cross-ratio law, the incompleteness of Evans 4.2 (`p4050`), and non-convexity (`ucModel_not_convex`).
5. `BinaryCubeAlgebraic.lean`: the `(a₀, a₁, b₀, b₁, s, t)` reparameterization, the decoupled Orbit-7 cuts, `uc_k159_poly`, `orbit24_incomplete_for_UC` and `uc_d175_cuts`.
6. `BinaryCubeElimination.lean`: Fourier–Motzkin elimination in one variable, `binary_UC_iff_5d_t_eliminated`, `uc_singleton_cut` and `uc_orbit1_orbit7_4d_necessary`.
7. `BinaryCubeATE.lean`: the ATE reduction `inUCModelATE_iff_4d_t_eliminated`, the disconnected identified set for `p4545` (`p4545_ate_iff`), and strict tightness over Evans 4.2 (`uc_ate_strictly_tighter_than_evans`).
8. `ManskiIVComparison.lean`: the strict nesting `IV ⊂ UC ⊂ Merged (Manski)`, sharpness of Manski's bounds (`inMergedModelATE_iff_manskiBounds`), Pearl's instrumental inequalities and all 16 Balke–Pearl bounds under IV (`inIVModel_implies_pearlIV`, `inIVModelATE_implies_balkePearl`), and the full-support counterexample `pStar` showing Balke–Pearl is invalid under UC (`pStar_inIVModelATE_iff`, `pStar_inUCModelATE_iff`, `balkePearl_invalid_under_UC`).
9. `BinaryCubeWitness.lean`: the closed-form witness of Sihag, Patra and Pan (2026, arXiv:2612.00261). Their Lemma 1, that the discriminant `R² − 4 p₅ p₈` of the witness is nonnegative (`uc_spp_disc_nonneg`), and their Theorem 1, that every binary UC distribution satisfies `W ≥ 0` (`uc_spp_witness_nonneg`). The bound is attained at the point mass `p₇ = 1` (`sppW_pointMass`).

`UCConstraints/Scope.lean` records what is proved and what is computed in R. To build the website, a Verso book plus a doc-gen4 API reference, run `lean/build-web.sh`. `.github/workflows/pages.yml` publishes it, with the R package site, to GitHub Pages.

**Not formalized in Lean (computed in R):**
- the reduction from 256 cuts to 204 facet cuts (32 trivial, 20 redundant), their 24 symmetry orbits under the order-16 group of global relabelings, and their 12 classes under the full order-64 relabeling group (computed with `rcdd` in exact rational arithmetic and cross-checked by LP);
- the fact that each of the 104 cuts in the 9 decoupled orbits is free of `s` or of `t`;
- the elimination of `s` for fixed `(a₀, a₁, b₀, b₁)`;
- the outer existential over `(a₀, a₁, b₀, b₁)`, which has no closed form.

### R: `r-pkg/` (the `ucbinary` package)

- `uc_build_cuts()`: the 204 facet cuts and their orbits.
- Fast certificates: `uc_evans_bounds()` (Evans 4.2), `uc_antidiag_cross_ratio_check()`, `uc_k159_poly_check()` and `uc_spp_witness_check()` (the Sihag–Patra–Pan witness).
- `uc_exact_st_check()`: exact `(s, t)` elimination for fixed `(a₀, a₁, b₀, b₁)`.
- **`uc_certify()`**: the certified decision procedure, a spatial branch-and-bound with McCormick envelopes. It returns one of three answers:
  - `member`, with a verified witness;
  - `non_member`, with a lower bound on the L1 distance to the model;
  - `unknown`, when the budget runs out.

  It runs in floating point by default. With `exact = TRUE`, non-membership is proved in exact rational arithmetic (for boxes above `tol_prune`), while membership is still witnessed in floating point within L1 tolerance `tol_member` (default `1e-10`).
- `uc_membership_check()`: the user-facing check. It runs the certificates, then a heuristic witness search, then `uc_certify()`. If the result is `unknown`, it retries once in exact mode.
- ATE & model comparisons: `uc_evans_ate_bounds()`, `uc_manski_ate_bounds()`, `uc_pearl_iv_check()`, `uc_balke_pearl_bounds()`, `uc_ate_feasible()`, `uc_ate_bracket()`, `uc_ate_gap_certify()` and `uc_ate_bounds()`. Together they compare Manski, Evans, UC (inner/outer bounds plus certified gaps), and binary IV (Balke–Pearl) bounds.
- Vignettes:
  - `vignette("getting-started", package = "ucbinary")` is a tutorial.
  - `vignette("characterization", package = "ucbinary")` gives the mathematical summary, how the R results correspond to the Lean theorems, and the certified benchmarks. It reads `inst/extdata/uc_benchmarks.rds`; set `UC_RECOMPUTE=1` to recompute.
- `inst/scripts/certify_benchmarks.R`: recomputes the benchmark cache (about an hour).
- `exploratory/`: the historical exploratory scripts (`01`–`47`). They are not part of the package, and their membership and coverage conclusions are superseded (see `exploratory/EXPLORATORY.md`).

Specificity, meaning how often true UC distributions are rejected, is measured on five test sets (917 distributions in total) in the characterization vignette (§4.4, §5.3). On all five test sets (917 distributions), the certified procedure never reports `non_member` for a true UC distribution (default mode uses floating-point LP bounds; in `exact = TRUE` mode, non-membership is proved in exact rational arithmetic for the exact rational distribution). The heuristic search alone misses some boundary and face cases.

## Related work

S. Sihag, P. Patra and A. K. Pan, *Full characterization of classicality in minimal no-input causal network: A noise-robust witness*, arXiv:2612.00261 (2026) — abbreviated SPP — is an independent, informal derivation of the same binary characterization, together with a new witness.

- **Their Theorem 2 is `binary_UC_iff_cuts`.** SPP prove that classicality is equivalent to the existence of response-type distributions $\alpha, \beta$ satisfying the supply–demand (Gale) inequalities. For binary variables their system is the same as the $256$ cut inequalities, cell for cell. Theirs is a paper proof for binary variables; ours is a Lean proof (`binary_UC_iff_cuts`), together with the general reduction `inUCModel_iff_inUCBilinear` for arbitrary finite observed alphabets.
- **224 inequalities, 204 facets.** SPP group the $224$ non-trivial inequalities into $15$ symmetry classes. Twenty of those inequalities are redundant — sums of Evans single-cell bounds — so the irredundant system is our $204$ facets in $12$ classes. Their class `C30o` is Evans (2012) Theorem 4.2 (Orbit 1).
- **Their Theorem 1 is the witness `W ≥ 0`.** It is a closed-form necessary condition, used in `uc_membership_check()` as the fast certificate `uc_spp_witness_check()` (certificate `"spp_w"`), and formalized in Lean as `uc_spp_witness_nonneg` (with `uc_spp_disc_nonneg` and `sppW_pointMass` in `lean/UCConstraints/BinaryCubeWitness.lean`). It is **not** a complete characterization: neither work gives a quantifier-free description of the model.
- **Their symmetry group (order 64) is the full relabeling group** of the $256$ cuts and $204$ facets; `uc_symmetries()` is its order-$16$ subgroup of global flips.

The claim-by-claim comparison, with its verification scripts and outputs, is in [`review/sihag-patra-pan-2026/`](review/sihag-patra-pan-2026/README.md).

## Quick Verification

```bash
# Lean: check the proofs and axioms
cd lean && lake build UCConstraints UCConstraints.Test.Smoke && cd ..

# Lean: build the website into lean/_site/
cd lean && ./build-web.sh && cd ..

# Website: assemble the overview page, r-pkg/docs/ and lean/_site/ into _pages/ and preview it
node site/build-pages.mjs --serve

# R: fast tests and R CMD check (from r-pkg/)
cd r-pkg
Rscript -e 'devtools::test()'
Rscript -e 'devtools::check()'

# R: slow regression tests against the independent reference results
UC_SLOW_TESTS=1 UC_SLOW_FROM_CACHE=1 Rscript -e 'devtools::test(filter = "certified-slow")'

# R: recompute the certified benchmark cache (about an hour)
Rscript inst/scripts/certify_benchmarks.R
```
