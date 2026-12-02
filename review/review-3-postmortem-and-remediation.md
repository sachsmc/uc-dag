# Review 3: `uc-dag-v1` Postmortem, Post-Reorganization Adversarial Review, and Remediation

- **Branch:** `master`
- **Commit range:** `861a10a` (post-reorganization baseline) through `9126991`
- **Date:** 2026-12-02

This document records (1) the postmortem and salvage audit of the earlier sibling attempt `../uc-dag-v1/`, (2) the post-reorganization adversarial review of `uc-dag-hermes/` (`r-pkg/`, `lean/`, `disseminate/`, CI), (3) the meta-review and integration of the 15 remediation items (**H1–H4, M1–M6, L1–L5**), and (4) the port of the Manski–UC–IV nesting and Balke–Pearl counterexample (Proposition 4) into Lean 4 and `ucbinary`.

---

## 1. Postmortem and Salvage Audit of `../uc-dag-v1/`

### What `uc-dag-v1/` established
- Derived the bilinear response-type representation $\sum_x q = \mu \otimes \nu$ and Gale/Hall cut form.
- Derived Evans's (2012) single-arm slice relaxation `(I1)–(I4)`, the closed-form criterion $\sqrt{a_{00}} + \sqrt{a_{11}} \le 1$, an incompleteness witness (`q0`), and a 6-line proof that the convex hull of $\mathcal{M}_{\mathrm{UC}}$ is the entire simplex $\Delta_7$.
- Proved **Proposition 3** (strict nesting $\mathrm{IV} \subsetneq \mathrm{UC} \subsetneq \mathrm{Merged\ (Manski)}$ in both marginal models and ATE intervals) and **Proposition 4** (explicit full-support counterexample $p^*$ interior to the binary IV model where the Balke–Pearl lower bound excludes the true UC ATE $= 0$).

### Where and why it stalled
1. **No global algebraic reduction.** Without the interventional–coupling coordinates $(a_0, a_1, b_0, b_1, s, t)$ and exact Fourier–Motzkin elimination of $t$, fixed-$\mu$ symbolic enumeration exploded immediately: at a single point $\mu = (1/2, 1/4, 1/8, 1/8)$, exact rational dual enumeration (`rcdd`) yielded 3,611 vertices (727 distinct linear ATE functions) and 10,579 extreme rays, compared with 8 linear functions per bound for Balke–Pearl.
2. **No certified decision procedure.** `uc-dag-v1` explored McCormick cell relaxations conceptually (`branch-A-union-bounds.tex`) but lacked a complete branch-and-bound membership/ATE solver with exact rational verification.
3. **Unverified artifacts and formalization gaps.** Claims of "certified sharp values" in `uc-dag-v1/research-log.md` reference a nonexistent `team/` directory, and `uc-dag-v1/lean/UCBounds/Prop4.lean` verified only arithmetic on $p^*$ while citing—rather than formalizing—the Balke–Pearl bound formula.

### Salvage decision
Proposition 3 (Manski $\supseteq$ UC $\supseteq$ IV nesting) and Proposition 4 (the $p^*$ counterexample) directly back item 4.10 of `disseminate/README.md` and were ported—and fully formalized without citation gaps—into `uc-dag-hermes/` (Section 4 below).

---

## 2. Post-Reorganization Adversarial Review

An adversarial audit was conducted across `r-pkg/` (R code, math, tests, vignettes, pkgdown), `lean/` (proofs, prose, Verso/doc-gen4 build), `disseminate/README.md`, top-level docs, and `.github/workflows/`.

### Core soundness verdict
**All primary mathematical theorems and certified benchmark claims held up:**
- Lean 4 proofs (`BinaryCuts`, `BinaryCube`, `BinaryCubeAlgebraic`, `BinaryCubeElimination`, `BinaryCubeATE`) are `sorry`-free, non-vacuous, and use only standard axioms `[propext, Classical.choice, Quot.sound]`.
- Concrete Lean witnesses (`p4050`, `p4545`, `pK159`, and the non-convexity pair `p1`/`p2`) match R cell-for-cell; Orbit-7 formulas and cut indices match R (barring one doc swap, **M1**).
- Certified benchmark counts (32/645 Evans-passing gaps, 61/61 exact rational non-members including `g74`, 0/917 false rejections on true UC draws) remain valid.

### Findings and remediation summary (15 items)

| ID | Severity | Finding | Resolution | Commit |
|---|---|---|---|---|
| **H1** | High | `uc_ate_bounds()` did not surface non-convergence when `uc_ate_bracket()` hit `max_nodes`; `uc_ate_bracket()` could return `±Inf` inner bounds and feed them into `seq()` | Return `NA_real_` on unwitnessed brackets, expose `complete` / `bracket_complete`, emit warning on non-convergence, guard grid construction with `is.finite(inner)` | `80d1a71` |
| **H2** | High | `uc_certificate_allowed()` checked `1L %in% unique(orbit[cut_rows])` and `all(c(1L, 7L) %in% ...)`, allowing Evans/`k159` fast certificates when only a *partial* subset of Orbit 1 or Orbit 7 rows was passed in `cut_rows` | Require the *complete* Orbit 1 (or Orbit 1 + Orbit 7) row sets before enabling Evans or `k159` certificates; added regression tests | `347188d` |
| **H3** | High | `.github/workflows/lean-site.yml` triggered and deployed on `main`, whereas the repository's default branch is `master`; missing Pages setup/concurrency safeguards | Updated workflow triggers/conditions to `master`, added safe concurrency and Pages setup | `2fe56ee` |
| **H4** | High | Overstated/inconsistent scientific and attribution claims across `disseminate/README.md`, `README.md`, `r-pkg/README.md`, and `getting-started.Rmd` (e.g., claiming exactness where membership is witnessed in floating point, unbacked item 4.10) | Aligned all four documents with `lean/UCConstraints/Scope.lean` (exact rational non-membership vs floating-point witness tolerance; clear R vs Lean boundaries) | `d6a7bbe` |
| **M1** | Medium | R cut numbers `127` and `176` were swapped in declaration names/comments in `lean/UCConstraints/BinaryCubeAlgebraic.lean` | Corrected cut number correspondence (`uc_orbit1_cut127` ↔ `uc_orbit1_cut176`) and updated `uc_k159_poly` proof references | `9e2b46d` |
| **M2** | Medium | `r-pkg/vignettes/characterization.Rmd` Section 3 table misattributed the anti-diagonal cross-ratio law's orbit | Fixed orbit attribution in the Section 3 table | `5b833a1` |
| **M3** | Medium | `uc_sample_true()` could draw zero-sum gamma vectors (producing `NaN`) under extreme `alpha_shape`; closed-form checks lacked `p` validation | Added underflow-safe Dirichlet sampler `.uc_rdirichlet4()` and input validation on closed-form certificate checks | `699ffde` |
| **M4** | Medium | `r-pkg/_pkgdown.yml` pointed to stale URL (`.../ucdag`), `DESCRIPTION` lacked `URL`/`BugReports`, `r-pkg/README.md` had a broken `../lean` link on the rendered site, and `r-pkg/docs/` was stale | Updated `_pkgdown.yml` and `DESCRIPTION` URLs, switched `lean/` link to GitHub URL, added `r-pkg/tools/check_site_links.R` and `.github/workflows/pkgdown.yml`, rebuilt `r-pkg/docs/` | `b9cbfda`, `18b1c7e` |
| **M5** | Medium | Double section numbering (manual numbers + `number_sections`) in `r-pkg/vignettes/characterization.Rmd` | Removed duplicate section numbering | `641b9bd` |
| **M6** | Medium | Understated runtime estimates in `getting-started.Rmd` and `r-pkg/README.md` | Replaced with measured typical vs hard-case timings and fast test suite timing | `471e29a` |
| **L1** | Low | `uc_verify_witness()` returned inconsistent field names (`q` vs `p_hat`/`q_x0`) on failure paths | Standardized failure-path return schema and updated tests/docs | `35d7dff` |
| **L2** | Low | Missing input validation in `uc_ate_bounds()`, `uc_ate_bracket()`, `uc_idx()`, and `cut_rows` | Added canonical `.uc_validate_p()` in `distributions.R` plus validation for `uc_idx()`, `cut_rows`, `delta`, `lo`/`hi` | `89ee9ea` |
| **L3** | Low | Latent `.uc_lpcdd_bound()` handling of `Inconsistent` boxes and LP status `2` in exact mode | Return `Inf` on inconsistent boxes in `.uc_lpcdd_bound()` and verify LP status `2` in exact mode | `1fa8208` |
| **L4** | Low | Minor Lean prose omissions (observed finiteness, cross-ratio positivity assumption, IIS provenance) | Clarified prose in `BilinearReduction`, `BinaryCube`, `BinaryCubeAlgebraic`, `Guide`, `Scope`, `lean/README.md`, and `characterization.Rmd` | `f65b915` |
| **L5** | Low | Ambient `/usr/bin/node` v12 failed with a cryptic `SyntaxError` in `lean/build-web.sh`; stale `.claude/worktrees/`; editor cruft in `.gitignore`; extdata reference parity | Added Node >= 18 guard in `lean/build-web.sh`, removed stale worktrees, updated `.gitignore`, synced `r-pkg/inst/extdata/reference/` with `review/independent/reference/` | `0c6e5b7` |

---

## 3. Meta-Review and Merge Integration (`18b1c7e`)

The 15 tasks were tracked on a Hermes Kanban board (`uc-dag-hermes`), with isolated `worktree` branches for code/Lean/vignette tasks and `dir` workspaces for `H4` and `L5`. Line-by-line meta-review of all 15 diffs caught and resolved **four cross-branch integration issues** before finalizing `master`:

1. **Duplicate `.uc_validate_p()` (M3 vs L2):** M3 defined `.uc_validate_p()` in `r-pkg/R/certificates.R` while L2 defined a canonical renormalizing version (including `bigq` support) in `r-pkg/R/distributions.R`. Removed the duplicate in `certificates.R` (`54467b8`) so one canonical validator serves the entire package and satisfies both test suites.
2. **`r-pkg/R/ate.R` merge (H1 + L2):** Combined H1's `complete` / `bracket_complete` / non-convergence warning / `is.finite(inner)` guard with L2's `.uc_validate_p()` and `p_cert` handling (`54467b8`).
3. **Missing `NAMESPACE` imports (M3):** `R CMD check` flagged `no visible global function definition for 'rexp' / 'rnorm'` in `.uc_rdirichlet4()`. Added `@importFrom stats rexp rnorm` to `r-pkg/R/ucbinary-package.R` and regenerated `NAMESPACE` (`18b1c7e`).
4. **Full pkgdown rebuild (M4):** Because M4 had originally built `r-pkg/docs/` before H1, H2, M3, and L1–L4 were merged, `roxygen2::roxygenise()` and `pkgdown::build_site()` (with pandoc 3.x) were re-run on the fully merged tree (`18b1c7e`). All 13 temporary `.worktrees/t_*` worktrees and `wt/t_*` branches were then removed.

*(Deployment note: `.github/workflows/lean-site.yml` deploys the Lean site to `https://sachsmc.github.io/uc-dag-hermes/`, which is also listed as the pkgdown URL in `r-pkg/_pkgdown.yml`. `.github/workflows/pkgdown.yml` only validates the build and does not deploy, so there is no conflict unless both sites are later deployed to the same root.)*

---

## 4. Port of Manski $\supseteq$ UC $\supseteq$ IV Nesting and Proposition 4 (`9126991`)

To complete item 4.10 of `disseminate/README.md`, the model comparison and Balke–Pearl counterexample from `../uc-dag-v1/` were ported and strengthened across Lean 4, `ucbinary`, vignettes, and docs:

- **Lean 4 — Chapter 8 (`lean/UCConstraints/ManskiIVComparison.lean`):**
  - Formalizes the merged (Manski) structural model (`MeasurableMergedSCM`) and binary IV model (`MeasurableUCSCM.isIV`, i.e., UC without $X \to Z$) at the same arbitrary measurable latent-space level as `MeasurableUCSCM`.
  - Proves `inIVModelATE_implies_inUCModelATE`, `inUCModelATE_implies_inMergedModelATE`, `inMergedModel_iff_mem_stdSimplex`, `inMergedModelATE_iff_manskiBounds`, `inUCModelATE_implies_manskiBounds`, `inIVModelATE_iff_inIVBilinearATE`, Pearl's instrumental inequalities (`inIVModel_implies_pearlIV`), and **all 16 Balke–Pearl (1997) bounds** (`inIVModelATE_implies_balkePearl`) — closing the unformalized citation gap from `uc-dag-v1`.
  - Proves strictness of both marginal inclusions and effect bounds (`inUCModel_pUCNotIV`, `not_inIVModel_pUCNotIV`, `inMergedModel_pNotUC`, `not_inUCModel_pNotUC`, `uc_ate_strictly_tighter_than_manski`).
  - Formalizes Proposition 4 end-to-end on the full-support distribution $p^*$ (`pStar`): `pStar_pos`, `pStar_pearlIV_eq` (both equal $9/10 < 1$), exact IV identified set `[11/25, 16/25]` (`pStar_inIVModelATE_iff`), exact UC identified set `[-1/5, 4/5]` (`pStar_inUCModelATE_iff`), and `balkePearl_invalid_under_UC`.
  - Wired into `UCConstraints.lean`, `literate.toml`, `Guide.lean`, `Scope.lean`, `Test/Smoke.lean` (50 audited theorems, up from 34), and `lean/README.md`.
- **R package `ucbinary` (`r-pkg/`):**
  - Added `r-pkg/R/iv_comparison.R` exporting `uc_manski_ate_bounds()`, `uc_pearl_iv_check()`, and `uc_balke_pearl_bounds()`.
  - Added `r-pkg/tests/testthat/test-iv-comparison.R` (185 assertions covering 50 random IV LP cross-checks, `pStar`, `pUCNotIV`, `pNotUC`, `anti_45_45`, `showcase`, input validation, and degenerate $P(Z = z) = 0$).
  - Added Section **6.3 Relation to the Manski and Balke–Pearl Bounds** and references to `r-pkg/vignettes/characterization.Rmd`, rebuilt `r-pkg/docs/`, and updated `README.md`, `r-pkg/README.md`, and `disseminate/README.md`.

---

## 5. Final Verification Status (`9126991`)

- **Lean 4 build & proof audit (`lean/build-web.sh` under Node 24):**
  - `lake build UCConstraints UCConstraints.Test.Smoke`: clean, 0 warnings, 0 `sorry`.
  - `UCConstraints/Test/Smoke.lean`: **50 / 50 declarations** depend only on `[propext, Classical.choice, Quot.sound]`.
  - Verso + `doc-gen4` site checks: **35 HTML pages, 11 project API pages, 0 missing local links or assets**.
  - Under ambient `/usr/bin/node` v12: Node >= 18 version guard exits cleanly with an actionable message.
- **R package `ucbinary` (`r-pkg/`):**
  - Fast `testthat` suite (including `test-iv-comparison.R` with 185 assertions): **0 failures, 0 warnings**.
  - Cached slow regression suite (`UC_SLOW_TESTS=1 UC_SLOW_FROM_CACHE=1`): **PASS 35 | FAIL 0 | WARN 0**.
  - `R CMD check --no-manual` (including full test suite, examples, and vignette rebuilds): **0 errors | 0 warnings | 0 notes** — `Status: OK`.
  - pkgdown site (`r-pkg/tools/check_site_links.R r-pkg/docs`): **32 HTML files, 831 internal links, 0 broken links**.
- **Repository state:** `master` at `9126991`, clean working tree, single checkout.
