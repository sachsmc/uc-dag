# Certified bounds on the ATE, with certified gaps

Computes the sharp bounds on the average treatment effect \\(P(Y(1)
= 1) - P(Y(0) = 1)\\) under the UC model for a distribution `p`, and
certifies gaps: intervals of ATE values that no realization attains.

## Usage

``` r
uc_ate_bounds(
  p,
  grid_n = 21L,
  gap_tol = 1e-04,
  exact = FALSE,
  n_restarts = 25L,
  seed = 42L,
  max_nodes = 30000L
)
```

## Arguments

- p:

  Length-8 distribution in canonical order: a numeric vector (for
  example from
  [`uc_dist()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)),
  or a gmp::bigq vector for an exact rational distribution.

- grid_n:

  Number of grid points between the inner bounds used to look for gaps.

- gap_tol:

  Tolerance of the ATE brackets and margin of the gap intervals.

- exact:

  If `TRUE`, certify the outer bounds and the gaps in exact rational
  arithmetic.

- n_restarts:

  Number of Nelder-Mead restarts in the heuristic witness search.

- seed:

  Random seed for the restarts.

- max_nodes:

  Node budget of each branch-and-bound run.

## Value

A list with

- `status`, `in_uc`: the membership of `p`, as in
  [`uc_membership_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md);
  the remaining fields are `NA` or empty unless `status` is `"member"`;

- `evans_bounds`: the Evans 4.2 ATE interval;

- `inner`: the smallest and largest ATE attained by verified
  realizations (`NA_real_` for a side if no witness was found);

- `outer`: bounds that no realization exceeds (up to LP tolerance);

- `outer_exact`: with `exact = TRUE`, the outer bounds proved in exact
  arithmetic, otherwise `NA`;

- `complete`: `TRUE` if both lower and upper
  [`uc_ate_bracket()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_bracket.md)
  runs converged within `gap_tol`, `FALSE` if either hit its budget (in
  which case a warning is also emitted), or `NA` when `status` is not
  `"member"`;

- `bracket_complete`: named logical vector `c(lower = , upper = )`
  giving the `complete` flag of each bracket;

- `uc_bounds`: equal to `inner`;

- `certified_gaps`: a list of intervals `c(lo, hi)` containing no
  attainable ATE;

- `disconnected`: `TRUE` if a certified gap lies strictly between the
  inner bounds, which proves that the identified set is not an interval;

- `connectedness`: always `"not_certified"` (see Details);

- `grid`, `grid_status`, `feasible`: the grid values, their
  [`uc_ate_feasible()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_feasible.md)
  status, and whether each is `"feasible"`;

- `witnesses`: the realizations attaining the lower and upper inner
  bounds (`lo`, `hi`).

## Details

The steps are: Evans 4.2 bounds
([`uc_evans_ate_bounds()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_evans_ate_bounds.md));
a membership check
([`uc_membership_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md)),
stopping if `p` is not a member; an upper and a lower bracket
([`uc_ate_bracket()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_bracket.md));
then a grid of `grid_n` ATE values between the inner bounds (plus 0 when
it lies inside), each tested with
[`uc_ate_feasible()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_feasible.md).
Each run of consecutive infeasible grid values is submitted to
[`uc_ate_gap_certify()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_gap_certify.md),
first widened to the neighbouring feasible values (less `gap_tol`),
then, if that fails, as the run itself.

The UC identified set of the ATE need not be an interval (the model is
not convex): for `anti_45_45` it is {-0.8, 0}, with a certified gap in
between. Gaps are found only between grid points, so the absence of a
certified gap does not show that the identified set is connected; this
is recorded as `connectedness = "not_certified"`.

If either
[`uc_ate_bracket()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_bracket.md)
call exhausts `max_nodes` before closing the `inner`–`outer` gap to
`gap_tol`, `complete` is `FALSE` (with per-side status in
`bracket_complete`) and a warning is emitted; in that case `outer`
remains valid while `inner` may not be sharp.

## References

Evans, R. J. (2012). Graphical methods for inequality constraints in
marginalized DAGs. *IEEE International Workshop on Machine Learning for
Signal Processing*.
[doi:10.48550/arXiv.1209.2978](https://doi.org/10.48550/arXiv.1209.2978)

## See also

[`uc_ate_bracket()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_bracket.md),
[`uc_ate_feasible()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_feasible.md),
[`uc_ate_gap_certify()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_gap_certify.md),
[`uc_evans_ate_bounds()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_evans_ate_bounds.md)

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
