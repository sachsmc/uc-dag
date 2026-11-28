# Exploratory scripts (`exploratory/01`–`exploratory/47`)

The numbered scripts (formerly `R/01`–`R/47`; moved here when `r-pkg/` became the `ucbinary` package, and excluded from the package build) are the historical record of how the characterization was found: the orbit analysis, the IIS extraction, the (s, t) elimination, and the search for closed-form inequalities. They are not part of the package, use absolute paths from the original development layout, and are not needed to reproduce any result in the vignette.

**Their conclusions about membership and coverage are superseded.** Wherever a script decides that a distribution is "not UC", or counts how many gaps a cut family "catches", it relies on a heuristic search: alternating LPs, or Nelder–Mead over the 4D Evans box (`is_infeas()`, `uc_4d_verified()`). A heuristic that fails to find a witness does not show that none exists (`review/independent-review-1.md`, P1). This applies in particular to:

- `41`–`42`: the 28-candidate gap list and the per-orbit coverage tables;
- `45`–`46`: the "true non-UC" audit of the 28 candidates and the incremental orbit-family counts (the source of the hard-coded Fig 4.5B numbers);
- `47`: the 126-cut checks and the 200-draw false-rejection count.

The maintained, certified versions of these results are computed by `inst/scripts/certify_benchmarks.R` with the package function `uc_certify()`, and are cached in `inst/extdata/uc_benchmarks.rds`. Exact algebraic facts in the scripts (the cut enumeration, orbit structure and closed-form inequalities) are re-verified by `tests/testthat/` and by the Lean development.
