# Independent cross-checks

These scripts are the independent checks of `ucbinary` that share no code or cut tables with
the R package (`r-pkg/`). They were written for `review/independent-review-1.md` and kept as
the check of the R module's certified solver (`review/independent-review-2.md`, Phase 0 and
Phase 7.4), and for card C4 of `review/confidence-bounds/PLAN.md` (the bounds over a
confidence region). The R scripts use the package only for the functions they test.

Run everything **from this directory** (`review/independent/`). R scripts load the package
source with `pkgload::load_all("../../r-pkg")`; set `UC_MODULE` to a file to source that
instead. Data and outputs go in `reference/`.

## Dependencies

- Python 3 with NumPy and SciPy (HiGHS through `scipy.optimize.linprog` for the Review 1
  solvers, SLSQP for the region check, `highspy` for `fastci2.py`)
- R with `rcdd`, `lpSolve` and `highs` (the last two for the region check)

## The independent solvers

| Script | What it does |
|---|---|
| `mccormick.py` | Spatial branch-and-bound over (α, β), with McCormick envelopes for α⊗β and the exact transport constraints. Decides UC membership: `member` (with witness), `nonmember`, or `unknown` at the node limit. A box is discarded when its relaxed L1 residual exceeds 1e-7. Usage: `python3 mccormick.py reference/dists.csv <max_nodes> [names...]` |
| `ate_bnb.py` | Numerical brackets for the ATE maximum and minimum (branch-and-bound on the ATE over the same relaxation, with incumbents from the fixed-α LP). Usage: `python3 ate_bnb.py reference/dists.csv <names...>` |
| `oracle.py` | An earlier Lipschitz-grid version over β. Correct but slow; kept for the record. |

## Bounds over a confidence region (card C4)

`review/confidence-bounds/` computes the confidence *set* for the ATE: every effect
compatible with some law `p` of the model with `2 n KL(phat || p) <= c`. The R package
(`ucbinary:::.uc_region_bracket()`) and the Python solver
(`confidence-bounds/assessment/fastci2.py`) follow one design, so agreement between them
could hide a shared mistake. This section checks both outer bounds by a different method:
direct local optimization of the effect.

### The model, written from the definition

Binary X, Y and Z. A person has a Z type `i = (z(0), z(1))` and a Y type
`j = (y(0), y(1))`, with `P(i) = alpha_i`, `P(j) = beta_j` and the two types independent. X
is a function of the two types, possibly randomized: `gamma[i, j] = P(X = 0 | i, j)`. Then

    p(0, y(j), z(i)) = alpha_i beta_j gamma[i, j]
    p(1, y(j), z(i)) = alpha_i beta_j (1 - gamma[i, j])

and the effect is `E[Y(1) - Y(0)] = beta_helped - beta_hurt`. `region_nlp.py` writes this
down from the README and the assessment, not from either solver.

### The check

`region_nlp.py` maximizes and minimizes the effect over (alpha, beta, gamma) subject to
`2 n KL(phat || p) <= c`, with SciPy's SLSQP from three independent sets of 47 starting
points (16 random, 6 sparse, 16 vertex, 9 aimed at the effect), keeping the best feasible
law. Every returned point is a law of the model, so its effect is **attained**: the result
is an inner bound. The constraint is recomputed exactly at the returned law before the law
is accepted (tolerance 1e-7 on the KL scale). A run that finds no feasible law is reported
as unfinished; a local search cannot show that no law exists.

At a cut-off of 1e-6 the region is a ball of radius about 5e-5, and the model reduces to one
law. `python3 region_nlp.py` then reproduces effect sets that are known without either
solver: pStar `[-0.20003, +0.80003]` (README: `[-0.2, 0.8]`), p4545
`[-0.80004, 0.00000]` (README: `{-0.8, 0}`) and (.25, .25, .25, 0, 0, 0, 0, .25)
`[-0.00010, +0.00051]` (assessment: 0 only). Output: `reference/known_laws.out`.

### Three-way comparison

    python3 region_cases.py                        # the inputs
    Rscript region_bounds.R reference/cases_raw.csv reference/r_bounds.csv
    python3 region_compare.py 10                   # Python and NLP, then the table
    python3 region_audit.py                        # recompute the constraint at every stored law

112 cases, 224 sides: the eight cases of C2's reference table with both cut-offs (`lr`,
15.6, and `lr_chisq`, 14.07), the 56 data sets of `assessment/rand1000.csv` at `lr`, and 40
new laws at n = 200 drawn from the model.

| File | Contents |
|---|---|
| `reference/cases_raw.csv` | The 112 cases: name, source, method, eight counts |
| `reference/new40_laws.csv` | alpha, beta, gamma and the law of the 40 new cases, with its effect |
| `reference/r_bounds.csv` | R: cut-off, outer, inner, status, nodes, seconds, per case and side |
| `reference/compare.csv` | All three solvers per case and side, with the differences, the flags and the NLP law (17 digits, so the constraint can be recomputed) |
| `reference/compare.out` | The summary of the comparison |
| `reference/audit.out` | `region_audit.py`: the constraint recomputed at every stored law |

R runs with `gap_tol = 1e-3`, `fastci2.py` with `gap = 1e-3`, `tol = 1e-3` and at most 2000
nodes.

**No violation.** The largest NLP effect outside R's outer bound is +6e-13 (case new05,
where R's bound is tight); outside Python's it is 0. Nothing is above 1e-6, so neither
solver's outer bound is contradicted.

Signed differences, positive = the NLP is more extreme than the other bound, over 224 sides:

| Difference | min | 5% | median | 95% | max |
|---|---|---|---|---|---|
| NLP − R outer | −0.0023 | −0.00098 | −0.00037 | −3e-6 | +6e-13 |
| NLP − Python outer | −0.0043 | −0.0010 | −0.00032 | −2e-7 | 0 |
| NLP − R inner | −0.00094 | +7e-6 | +4.0e-5 | +4.5e-4 | +9.5e-4 |
| NLP − Python inner | −0.00095 | −2e-6 | +1.1e-6 | +4.5e-4 | +9.4e-4 |

| Group | Sides | max NLP − R outer | max NLP − Python outer | median NLP − R inner |
|---|---:|---:|---:|---:|
| C2 reference | 32 | −1.0e-6 | −9e-8 | +2.5e-5 |
| rand1000 | 112 | 0 | 0 | +2.5e-5 |
| new40 | 80 | +6e-13 | −2e-7 | +5.4e-5 |

So the NLP stays inside both outer bounds (by a median of about 4e-4, which is the search
tolerance of the outer searches) and agrees with both *inner* bounds to about 1e-3 on both
sides. **No case is above 0.01** on any of the four differences, so there is nothing to
explain beyond these tolerances. The largest shortfall is two_n1000 (lower, both cut-offs),
where the NLP is 9.4e-4 inside R's inner bound: that is the local search, not a loose bound,
because other starting points reach R's inner bound (a probe with three other seeds gave
−0.897486 against R's −0.897471). The largest NLP effect *outside* an outer bound, +6e-13,
is rounding.

- Unfinished: 7 of 224 R sides and 7 of 224 Python sides, the same cases (rand005 upper,
  rand012 lower, rand042 both, new20 upper, new25 both) at the 4000-node and 2000-node
  limits. Their outer bounds are valid but looser, and no NLP effect reaches them.
- The NLP found a feasible law on every side (12 to 141 of the 141 runs per side).
- `region_audit.py` reads the laws back from `compare.csv` and recomputes the constraint:
  224 laws, largest KL excess 9.7e-8 over the cut-off, 0 failing the 1e-7 test, largest
  |sum(law) − 1| 4e-16, and no effect outside an outer bound (largest 0, the rounding
  above).
- For the 40 new laws the effect of the generating law is inside [NLP min, NLP max] in 40 of
  40 cases.
- The `lr_chisq` rows reproduce C2's reference table
  (`confidence-bounds/region-solver/reference.out`) to the five decimals printed there, and
  `fastci2.out` to about 3e-4 (that run used `tol = 0.02`, this one 1e-3).

### Caveats

- Everything is floating point. The NLP is a **local** search: its numbers are attained
  effects, not bounds on what is attainable. A small value does not prove that nothing more
  extreme exists, and a large one does not prove a violation without checking the law.
- The NLP covers the likelihood region and the UC model only, not the box region or the IV
  model.
- The comparison inherits R's `gap_tol` and the Python solver's `gap` and `tol`. The Python
  inner bounds can sit up to `tol` above the cut-off; `py_kl` in `compare.csv` is the
  recomputed constraint value of the Python witness.

## Checks of the R module and the vignette

*Note:* The historical Review 1 R check scripts below (`chk_mono.R`, `chk_figs.R`,
`chk_misc.R`, `chk_extra.R`, `slice*.R`, `bnd*.R`, `w12.R`) were written against `master`
(`61b8fa2`) before the remediation API changes (removal of `in_uc` from relaxation modes and
`refine` from `uc_ate_bounds()`). `chk_cuts.R` and the Python solvers (`mccormick.py`,
`ate_bnb.py`) run directly against the current repository.

| Script | Check |
|---|---|
| `dump.R` | Writes `reference/dists.csv`: the benchmark gaps, all 643 Evans-passing `set.seed(999)` Dirichlet(0.12) draws, the hand-built cases and four `uc_sample_true(15, 0.3, seed = 7)` draws. |
| `chk_cuts.R` | Checks the 204 facets: each is one of the 256 Hall cuts; none is redundant; together with the simplex constraints they imply all 256. Also orbit sizes, D0 values and whether the 104 decoupled cuts separate. |
| `chk_misc.R` | Fig 4.1A slice arithmetic and how much of the ε = 0 face passes Evans; `uc_evans_bounds()` against a brute-force grid; false rejections on draws with deterministic 0/1 kernels. |
| `chk_mono.R` | g300 and g741 under the 104 / 106 / 126 / 204 cut families; recomputes the hard-coded Fig 4.5B counts. |
| `chk_figs.R` | Fig 4.2 slice for `p_ok`; the `pK159` Lean witness against the Orbit 1 / 24 / 7 cuts; R's ATE bounds for the Fig 6.2 cases. |
| `chk_extra.R` | R full-mode verdicts on the five gaps the Alt-LP screen missed. |
| `slice.R`, `slice.py`, `slice_w.py`, `slice_w.R` | Fig 4.1B: R's classification at 6 restarts, the independent classification, and the witnesses re-checked with R's `uc_verify_witness()`. |
| `slice43.R`, `slice43.py`, `slice43_w.py`, `slice43_v.R`, `slice43_r.R` | The same for Fig 4.3 (22 restarts; R rerun at 150). |
| `diag.R` | Shows that R's own exact (s,t) check accepts the independent witnesses, so the misses come from the outer search. |
| `boundary.py`, `bnd_w.py`, `bnd.R`, `bnd_v.R` | Near-boundary points: bisection from each gap toward the uniform distribution, then R's verdicts at 25 and 200 restarts and witness verification. `boundary.py` takes about 20 min. |
| `w12.py`, `w12.R` | Draw 12: a witness for the ATE upper bound and R's `uc_ate_feasible()` at 20 and 200 restarts. |

## Reference outputs (`reference/`)

| File | Contents |
|---|---|
| `dists.csv` | All distributions (cells in R order: p000, p100, p010, p110, p001, p101, p011, p111). Benchmark draws are named `g<k>` for draw k. |
| `classification.csv` | Verdicts for all 652 distributions: 33 `non_member` (30 draw gaps plus `anti_40_50`, `p_diag`, `pK159`), all others `member`. **One correction:** the Python solver classified `g74` as `member` because HiGHS returned a slightly negative residual (−3.8e-8), which passed its acceptance test. The R certified solver in exact rational arithmetic (`tol_prune = 1e-11`) shows `g74` is at L1 distance ≥ 2.88e-10 from the UC model, and this file was corrected to `non_member`. |
| `slice.csv`, `slice_w.csv` | Fig 4.1B points (name suffix `_c<R class>`) and the independent witnesses for the points R misclassified. |
| `slice43.csv`, `slice43_w.csv` | Fig 4.3 points and witnesses (full precision). |
| `boundary_members.csv`, `boundary_w.csv` | Near-boundary members (λ and p) and their witnesses. |
| `ate_brackets.txt` | Archived numerical ATE brackets for `p4545`, draws 3, 6, 11 and 12, and `p_ok`. |
| `w12.txt` | An (α, β) witness for draw 12 (ATE ≈ 0.6166). |
| `cases_raw.csv`, `new40_laws.csv` | Card C4: the 112 cases and the 40 new laws with their parameters. |
| `r_bounds.csv` | Card C4: R's cut-offs, outer and inner bounds, status, nodes and seconds. |
| `compare.csv`, `compare.out` | Card C4: the three solvers side by side, the differences, and the summary. |
| `known_laws.out` | Card C4: the NLP against the effect sets of three laws that are known without either solver. |

## Caveats

The solvers use floating-point HiGHS. The current membership script repairs each candidate
transport plan to fit its product supplies, reconstructs the observed law, and accepts when
the L1 residual is at most 1e-10. It keeps boxes after LP failures other than reported
infeasibility. The archived results predate those changes, including the negative-residual
acceptance described for `g74`. Use the R rational solver to verify close refutations.
