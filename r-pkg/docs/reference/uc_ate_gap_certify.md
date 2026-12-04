# Certify a gap in the ATE identified set

Certifies that no UC realization of `p` has its ATE in \\(\[lo, hi\]\\),
by running
[`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md)
in full mode with `ate_range = c(lo, hi)` and no closed-form
certificates.

## Usage

``` r
uc_ate_gap_certify(
  p,
  lo,
  hi,
  exact = FALSE,
  max_nodes = 20000L,
  time_limit = Inf,
  tol_member = 1e-10,
  return_proof = FALSE
)
```

## Arguments

- p:

  Length-8 distribution in canonical order: a numeric vector (for
  example from
  [`uc_dist()`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist.md)),
  or a gmp::bigq vector for an exact rational distribution.

- lo, hi:

  Numeric or [`gmp::bigq`](https://rdrr.io/pkg/gmp/man/bigrational.html)
  endpoints of the ATE interval to exclude.

- exact:

  If `TRUE`, discard boxes only on bounds verified in exact rational
  arithmetic, making `"non_member"` rigorous. Slower. A double `p` is
  read as the rational law with exactly its binary64 values, so pass a
  gmp::bigq vector to give a decimal or rational law exactly. The first
  such call in a session warns (condition class
  `ucbinary_exact_double`);
  `options(ucbinary.warn_exact_double = FALSE)` silences the warning.

- max_nodes:

  Maximum number of boxes to expand before giving up with status
  `"unknown"`.

- time_limit:

  Elapsed-time budget in seconds, checked between solver calls. An
  individual solver call can finish after the deadline.

- tol_member:

  A candidate is accepted as a witness when its a posteriori residual is
  at most this.

- return_proof:

  With `exact = TRUE`, return the rational refutation and its partition
  for
  [`uc_check_proof()`](https://sachsmc.github.io/uc-dag/r/reference/uc_check_proof.md).

## Value

A list with `status` (`"gap"`, `"not_gap"` or `"unknown"`), `interval`,
`interval_exact` when exact mode is requested, `evidence`, and the full
`certify` result. A gap is verified in rational arithmetic in exact
mode. A positive counterexample in exact mode carries a rational witness
for the target law and effect range.

## See also

[`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bounds.md),
which searches for gaps automatically

## Examples

``` r
p4545 <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
uc_ate_gap_certify(p4545, -0.7, -0.1)$status
#> [1] "gap"
```
