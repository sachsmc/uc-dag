# Certify a gap in the ATE identified set

Certifies that no UC realization of `p` has its ATE in \\(\[lo, hi\]\\),
by running
[`uc_certify()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certify.md)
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
  tol_member = 1e-10
)
```

## Arguments

- p:

  Length-8 distribution in canonical order: a numeric vector (for
  example from
  [`uc_dist()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)),
  or a gmp::bigq vector for an exact rational distribution.

- lo, hi:

  The ATE interval to exclude.

- exact:

  If `TRUE`, discard boxes only on bounds verified in exact rational
  arithmetic, making `"non_member"` rigorous. Slower.

- max_nodes:

  Maximum number of boxes to expand before giving up with status
  `"unknown"`.

- time_limit:

  Maximum elapsed time in seconds before giving up with status
  `"unknown"`.

- tol_member:

  A candidate is accepted as a witness when its a posteriori residual is
  at most this.

## Value

A list with

- `status`: `"gap"` (certified: no realization has ATE in the interval;
  a proof when `exact = TRUE`), `"not_gap"` (a realization with ATE in
  the interval was found), or `"unknown"` (budget exhausted);

- `interval`: `c(lo, hi)`;

- `certify`: the full
  [`uc_certify()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certify.md)
  result.

## See also

[`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_bounds.md),
which searches for gaps automatically

## Examples

``` r
p4545 <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
uc_ate_gap_certify(p4545, -0.7, -0.1)$status
#> [1] "gap"
```
