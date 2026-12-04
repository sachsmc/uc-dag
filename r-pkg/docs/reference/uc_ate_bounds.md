# Certified bounds on the ATE, with certified gaps

Checks compatibility and searches for extreme ATE values and possible
gaps in between. The two
[`uc_ate_bracket()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bracket.md)
calls handle the extreme values. Numerical checks at individual ATE
values propose candidate gaps. Each reported rational gap is verified
with
[`uc_ate_gap_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_gap_certify.md).

## Usage

``` r
uc_ate_bounds(
  p,
  grid_n = 21L,
  gap_tol = 1e-04,
  exact = FALSE,
  n_restarts = 25L,
  seed = 42L,
  max_nodes = 30000L,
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

- grid_n:

  Number of candidate ATE values to test between the endpoints. Use zero
  to skip gap discovery.

- gap_tol:

  Width requested of each bracket and margin for widening gaps.

- exact:

  Use rational attainment and exclusion checks. A double `p` is read as
  the rational law with exactly its binary64 values (see
  [`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md));
  pass a gmp::bigq vector for a decimal law.

- n_restarts:

  Number of Nelder-Mead restarts in the heuristic witness search.

- seed:

  Random seed for the restarts.

- max_nodes:

  Maximum box expansions per branch-and-bound search.

- time_limit:

  Shared elapsed-time budget in seconds. Individual solver calls can
  finish after the deadline.

- tol_member:

  A candidate is accepted as a witness when its a posteriori residual is
  at most this.

- return_proof:

  Retain available rational refutation proofs, including for gaps and
  outer bounds.

## Value

Membership `status`, `in_uc` and evidence. For a compatible law the
result also contains `evans_bounds`, numeric and rational endpoint
fields as in
[`uc_ate_bracket()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bracket.md),
`complete`, `bracket_complete`, and `numerical_complete`. `uc_bounds` is
an alias for `inner`. Gap results appear in `numerical_gaps`,
`certified_gaps`, and `rational_gaps`. `rational_witnesses` records
exact support for endpoint and gap claims. The `grid`, `grid_status` and
`feasible` fields summarize numerical gap discovery. With
`return_proof = TRUE`, `outer_proofs` and `gap_proofs` retain the
relevant rational search partitions.

## Details

`disconnected` is true only when a rational refutation excludes an
interval strictly between two rational witnesses for the same law. It is
false when the search has found no such proof. `connectedness` is always
`"not_certified"`.

With `exact = TRUE`, the membership stage requires rational attainment
and the ATE brackets distinguish exact results from numerical proposals.
`complete` refers to numerical convergence in default mode and to an
exact bracket of the requested width in exact mode. A warning identifies
sides that did not converge.

## References

Evans, R. J. (2012). Graphical methods for inequality constraints in
marginalized DAGs. *IEEE International Workshop on Machine Learning for
Signal Processing*.
[doi:10.48550/arXiv.1209.2978](https://doi.org/10.48550/arXiv.1209.2978)

## See also

[`uc_ate_bracket()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bracket.md),
[`uc_ate_feasible()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_feasible.md),
[`uc_ate_gap_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_gap_certify.md),
[`uc_evans_ate_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_evans_ate_bounds.md)

## Examples

``` r
# \donttest{
# A disconnected identified set: the ATE is either -0.8 or 0
p4545 <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
b <- uc_ate_bounds(p4545, grid_n = 9)
b$inner
#> [1] -0.8  0.0
b$certified_gaps
#> [[1]]
#> [1] -0.7999 -0.0001
#> 
b$disconnected
#> [1] TRUE
# }
```
