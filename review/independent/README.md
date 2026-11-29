# Independent cross-check (Review 1)

These scripts were written for `review/independent-review-1.md` and kept here as the independent check of the R module's certified solver (`review/independent-review-2.md`, Phase 0 and Phase 7.4). They share no code or cut tables with the R package `ucbinary` (`r-pkg/`). The R scripts use the package only for the functions they test.

Run everything **from this directory** (`review/independent/`). R scripts load the package source with `pkgload::load_all("../../r-pkg")`; set `UC_MODULE` to a file to source that instead. Data and outputs go in `reference/`.

## Dependencies

- Python 3 with NumPy and SciPy ≥ 1.9 (HiGHS through `scipy.optimize.linprog`)
- R with `rcdd` and `lpSolve`

## The independent solvers

| Script | What it does |
|---|---|
| `mccormick.py` | Spatial branch-and-bound over (α, β), with McCormick envelopes for α⊗β and the exact transport constraints. Decides UC membership: `member` (with witness), `nonmember`, or `unknown` at the node limit. A box is discarded when its relaxed L1 residual exceeds 1e-7. Usage: `python3 mccormick.py reference/dists.csv <max_nodes> [names...]` |
| `ate_bnb.py` | Certified brackets for the ATE maximum and minimum (branch-and-bound on the ATE over the same relaxation; incumbents from the exact LP with α fixed). Usage: `python3 ate_bnb.py reference/dists.csv <names...>` |
| `oracle.py` | An earlier Lipschitz-grid version over β. Correct but slow; kept for the record. |

## Checks of the R module and the vignette

*Note:* The historical Review 1 R check scripts below (`chk_mono.R`, `chk_figs.R`, `chk_misc.R`, `chk_extra.R`, `slice*.R`, `bnd*.R`, `w12.R`) were written against `master` (`61b8fa2`) before the remediation API changes (removal of `in_uc` from relaxation modes and `refine` from `uc_ate_bounds()`). `chk_cuts.R` and the Python solvers (`mccormick.py`, `ate_bnb.py`) run directly against the current repository.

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
| `ate_brackets.txt` | Certified ATE brackets for `p4545`, draws 3, 6, 11 and 12, and `p_ok`. |
| `w12.txt` | An (α, β) witness for draw 12 (ATE ≈ 0.6166). |

## Caveats

The solvers run in floating point (HiGHS tolerances), not exact arithmetic. A `nonmember` verdict means the relaxed L1 residual exceeds 1e-7 on every box. A `member` verdict comes with a witness, and these were re-checked in R. Six near-boundary witnesses verified only to about 1e-8. `mccormick.py` accepts a witness whose LP residual is ≤ 1e-9, which includes slightly negative LP values. That is how `g74` was misclassified; treat any distribution within about 1e-8 of the model as unresolved by these scripts.
