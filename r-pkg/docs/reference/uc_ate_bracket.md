# Certified bracket for the largest or smallest ATE

Brackets the maximum (`side = "upper"`) or minimum (`side = "lower"`)
ATE over all UC realizations of `p` between an attained value and a
bound.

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
  init_witness = NULL
)
```

## Arguments

- p:

  Length-8 distribution in canonical order: a numeric vector (for
  example from
  [`uc_dist()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)),
  or a gmp::bigq vector for an exact rational distribution.

- side:

  `"upper"` for the largest ATE, `"lower"` for the smallest.

- gap_tol:

  Target width of the bracket.

- max_nodes:

  Maximum number of boxes to expand before giving up with status
  `"unknown"`.

- time_limit:

  Maximum elapsed time in seconds before giving up with status
  `"unknown"`.

- exact:

  If `TRUE`, discard boxes only on bounds verified in exact rational
  arithmetic, making `"non_member"` rigorous. Slower.

- tol_member:

  A candidate is accepted as a witness when its a posteriori residual is
  at most this.

- init_witness:

  Optional starting realization `list(alpha = , beta = )`, for example
  from
  [`uc_membership_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md).

## Value

A list with

- `side`: the argument;

- `inner`: the ATE of the best realization found (`NA_real_` if no
  realization was found within the budget);

- `outer`: the bound on the extreme ATE (`NA_real_` if the root LP
  failed or no relaxation box remained feasible);

- `outer_exact`: with `exact = TRUE`, the bound proved in exact
  arithmetic, otherwise `NA`;

- `witness`: the realization attaining `inner`: a list with `alpha`,
  `beta`, `residual` and `ate`;

- `nodes`: number of boxes expanded;

- `complete`: `FALSE` if the budget ran out.

## Details

A branch-and-bound over \\((\alpha, \beta)\\) optimizes the ATE over the
McCormick relaxation with the transport constraints imposed exactly.
Incumbents come from the exact LP with \\(\alpha\\) fixed and are
verified a posteriori, so `inner` is the ATE of a realization (residual
at most `tol_member`). `outer` is the relaxation bound at termination:
no realization has a more extreme ATE, up to LP tolerance. The search
stops when `outer` and `inner` differ by at most `gap_tol`
(`complete = TRUE`) or when the budget runs out (`complete = FALSE`, and
`outer` is the bound reached).

With `exact = TRUE`, a final exact-arithmetic run of
[`uc_ate_gap_certify()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_gap_certify.md)
proves that no realization has an ATE beyond `outer_exact` (`outer`
widened by `gap_tol`).

The function assumes that `p` is in the model; use
[`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_bounds.md),
which checks membership first, otherwise.

## See also

[`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_bounds.md)

## Examples

``` r
d <- uc_sample_true(1, alpha_shape = 0.5, seed = 3)
b <- uc_ate_bracket(d$p, "upper", gap_tol = 1e-3)
c(inner = b$inner, outer = b$outer)
#>     inner     outer 
#> 0.3331094 0.3339435 
```
