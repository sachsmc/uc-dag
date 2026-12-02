# Evans (2012) Theorem 4.2 compatibility check

Closed-form check of the necessary condition of Evans (2012, Theorem
4.2) for the UC graph, and the resulting intervals for \\(P(Y(x) =
0)\\).

## Usage

``` r
uc_evans_bounds(p, tol = 1e-12)
```

## Arguments

- p:

  Length-8 distribution in canonical order (see
  [`uc_dist()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)).

- tol:

  Floating-point tolerance on the interval and discriminant tests.

## Value

A list with `ok` (`TRUE` if the condition holds for both \\(\xi = 0,
1\\)), and `x0`, `x1`: `NULL` if the condition fails for that \\(\xi\\),
otherwise a list with `b_lo`, `b_hi` (the feasible interval for
\\(P(Y(\xi) = 0)\\)) and `p00`, `p01`, `p10`, `p11`, the cells \\(p(\xi,
y, z)\\) indexed by \\(yz\\).

## Details

For each \\(\xi \in \\{0, 1\\}\\), the condition requires an interval of
values \\(b = P(Y(\xi) = 0)\\) compatible with the four cells \\(p(\xi,
y, z)\\): \\(b\\) must lie between \\(P(X = \xi, Y = 0)\\) and \\(1 -
P(X = \xi, Y = 1)\\) and between the roots of two quadratics. The
condition is equivalent to the 8 cuts of orbit 1 of
[`uc_build_cuts()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_build_cuts.md).
It is necessary for UC membership but not sufficient.

## References

Evans, R. J. (2012). Graphical methods for inequality constraints in
marginalized DAGs. *IEEE International Workshop on Machine Learning for
Signal Processing*.
[doi:10.48550/arXiv.1209.2978](https://doi.org/10.48550/arXiv.1209.2978)

## See also

[`uc_evans_ate_bounds()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_evans_ate_bounds.md),
[`uc_membership_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md)
with `mode = "evans_only"`

## Examples

``` r
# anti_40_50 passes Evans 4.2 but is not in the UC model
p <- uc_dist(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
uc_evans_bounds(p)$ok
#> [1] TRUE
# this one fails Evans 4.2
uc_evans_bounds(uc_dist(0, 0, 0.80, 0.10, 0.05, 0.05, 0, 0))$ok
#> [1] FALSE
```
