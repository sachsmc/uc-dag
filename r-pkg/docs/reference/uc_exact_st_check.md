# Decide the cuts for fixed interventional marginals

For fixed interventional marginals \\((a_0, a_1, b_0, b_1)\\), decides
whether some pair of counterfactual couplings \\((s, t)\\) makes the
response-type distributions satisfy the cuts in `cut_rows`.

## Usage

``` r
uc_exact_st_check(p, a0, a1, b0, b1, cut_rows = NULL, tol = 1e-10)
```

## Arguments

- p:

  Length-8 distribution in canonical order (see
  [`uc_dist()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)).

- a0, a1:

  \\(P(Z(0) = 0)\\) and \\(P(Z(1) = 0)\\).

- b0, b1:

  \\(P(Y(0) = 0)\\) and \\(P(Y(1) = 0)\\).

- cut_rows:

  Rows of
  [`uc_build_cuts()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_build_cuts.md)
  to impose; `NULL` for all 204.

- tol:

  Feasibility tolerance on the cut slacks.

## Value

A list with

- `ok`: `TRUE` if a feasible \\((s, t)\\) was found;

- `margin`: the best value found of the smallest slack (the width of the
  feasible \\(t\\)-interval); negative when infeasible;

- `s`, `t`: the best point found (`NA` when the coupling intervals are
  empty or a pure-\\(s\\) cut already fails).

## Details

The marginals are \\(a\_\xi = P(Z(\xi) = 0)\\) and \\(b\_\xi = P(Y(\xi)
= 0)\\), and the response-type distributions are \$\$\alpha = (s,\\
a_1 - s,\\ a_0 - s,\\ 1 - a_0 - a_1 + s),\qquad \beta = (t,\\ b_1 - t,\\
b_0 - t,\\ 1 - b_0 - b_1 + t),\$\$ with \\(s \in \[\max(0, a_0 + a_1 -
1), \min(a_0, a_1)\]\\) and \\(t\\) in the analogous interval. For fixed
\\(s\\) each cut is linear in \\(t\\), so \\(t\\) is eliminated by
intersecting intervals (Lean: `binary_UC_iff_5d_t_eliminated`). The
remaining one-dimensional question in \\(s\\) is settled by evaluating
the interval endpoints, the points where a \\(t\\)-coefficient changes
sign, and the roots of the pairwise crossings of the \\(t\\)-bounds
(quadratics in \\(s\\)).

The algorithm is exact, but it runs in floating point: a cut counts as
satisfied when its slack is at least `-tol`. It is a building block of
the heuristic witness search in
[`uc_membership_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md);
it does not decide membership on its own, since \\((a_0, a_1, b_0,
b_1)\\) must also be found.

## See also

[`uc_build_cuts()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_build_cuts.md),
[`uc_evans_bounds()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_evans_bounds.md)
(whose intervals bound \\(b_0, b_1\\))

## Examples

``` r
p <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
# A realization of anti_45_45 has alpha = (0.5, 0, 0, 0.5), beta = (0, 0.9, 0.1, 0):
uc_exact_st_check(p, a0 = 0.5, a1 = 0.5, b0 = 0.1, b1 = 0.9)
#> $ok
#> [1] TRUE
#> 
#> $margin
#> [1] -1.387779e-16
#> 
#> $s
#> [1] 0.5
#> 
#> $t
#> [1] 6.938894e-17
#> 
```
