# Scripts of the calibration study (card O2)

The report is `../calibration.md`. Run each script from this directory with `Rscript`, in this order. `UC_JOBS` sets the number of cores (default 15). Needed: a C compiler, `pkgload`, `highs`, `nnls`. No package code is changed.

| Script | What it does | Output |
|---|---|---|
| `common.R`, `em.c`, `laws.R` | Shared functions: T(d) by bisection with the package solver, and a fast EM upper bound on T(d); the study laws | |
| `crosscheck.R` | EM against the package solver, 120 cases | `crosscheck.out` |
| `exact.R`, `exact-limit.R`, `benchmark.R` | Two families of laws with a closed form for T(d) | `*.out` |
| `cone.R` | Large-sample bound at fixed laws, for all kinds of support patterns | `cone.out`, `cache/cone.rds` |
| `search.sh` (`search.R`) | Adversarial search against the cut-off 2.71 | `search-<n>-<own or set>.out` |
| `search-check.R` | The package solver on samples from the laws found | `search-check.out` |
| `search-candidate.sh` (`search-candidate.R`) | Adversarial search against the cut-off 8 | `candidate-<n>-<own or set>.out` |
| `simulate.R` | Distribution of T(d) at 16 laws | `simulate.out` |
| `widths.R` | Widths of six methods on the same samples, and the gap | `widths.out` |
| `resample.R` | Subsampling and bootstrap cut-offs | `resample.out` |
| `check-cost.R` | The model check at the cut-off 8; computing time | `check-cost.out` |

`own`: the statistic is T at the true effect. `set`: the largest T over several effects of the identified set.
