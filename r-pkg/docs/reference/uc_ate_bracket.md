# Certified bracket for the largest or smallest ATE

Searches for the largest or smallest compatible ATE. The numerical
search returns `inner_approx` from a tolerance witness and `outer` from
floating-point LP relaxations. The latter is a numerical estimate.

## Usage

``` r
uc_ate_bracket(
  p,
  side = c("upper", "lower"),
  gap_tol = 1e-04,
  max_nodes = 30000L,
  time_limit = Inf,
  exact = FALSE,
  tol_member = 1e-10,
  init_witness = NULL,
  return_proof = FALSE
)
```

## Arguments

- p:

  Length-8 distribution in canonical order: a numeric vector (for
  example from
  [`uc_dist()`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist.md)),
  or a gmp::bigq vector for an exact rational distribution.

- side:

  `"upper"` for the largest ATE or `"lower"` for the smallest.

- gap_tol:

  Target width of the bracket.

- max_nodes:

  Maximum number of boxes to expand before giving up with status
  `"unknown"`.

- time_limit:

  Elapsed-time budget in seconds, checked between solver calls. An
  individual solver call can finish after the deadline.

- exact:

  If `TRUE`, discard boxes only on bounds verified in exact rational
  arithmetic, making `"non_member"` rigorous. Slower. A double `p` is
  read as the rational law with exactly its binary64 values, so pass a
  gmp::bigq vector to give a decimal or rational law exactly. The first
  such call in a session warns (condition class
  `ucbinary_exact_double`);
  `options(ucbinary.warn_exact_double = FALSE)` silences the warning.

- tol_member:

  A candidate is accepted as a witness when its a posteriori residual is
  at most this.

- init_witness:

  Optional starting candidate `list(alpha = ..., beta = ...)`.

- return_proof:

  With `exact = TRUE`, return the rational refutation and its partition
  for
  [`uc_check_proof()`](https://sachsmc.github.io/uc-dag/r/reference/uc_check_proof.md).

## Value

A list with `side`, `inner`, `inner_approx`, `outer`, `outer_exact`,
`inner_rational`, `outer_rational`, `witness`, `approximate_witness`,
`exact_target`, `outer_proof`, `nodes`, `complete` and
`numerical_complete`. In default mode `inner` is numerical. In exact
mode it displays `inner_rational` when available. `outer_exact` is an
outward-rounded display of `outer_rational`. A missing endpoint or bound
is represented by `NA` in the numeric fields.

## Details

With `exact = TRUE`, the function independently tries to recover an
exact rational witness and to verify a one-sided bound. The numerical
search guides this verification. Exact-mode completion requires an
attained endpoint and a verified bound within `gap_tol`. A rational
witness is sufficient for exact attainment. Failure to recover one can
leave the endpoint unresolved.

This function assumes compatibility. Use
[`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bounds.md)
for a search that checks membership first.

## See also

[`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bounds.md)

## Examples

``` r
d <- uc_sample_true(1, alpha_shape = 0.5, seed = 3)
b <- uc_ate_bracket(d$p, "upper", gap_tol = 1e-3)
c(inner = b$inner, outer = b$outer)
#>     inner     outer 
#> 0.3331094 0.3339435 
```
