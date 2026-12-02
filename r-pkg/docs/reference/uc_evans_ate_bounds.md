# Evans (2012) bounds on the ATE

Closed-form outer bounds on the ATE implied by Evans's Theorem 4.2: the
interval \\(\[b_0^{lo} - b_1^{hi},\\ b_0^{hi} - b_1^{lo}\]\\), where
\\(\[b\_\xi^{lo}, b\_\xi^{hi}\]\\) is the range of \\(P(Y(\xi) = 0)\\)
from
[`uc_evans_bounds()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_evans_bounds.md).

## Usage

``` r
uc_evans_ate_bounds(p, tol = 1e-12)
```

## Arguments

- p:

  Length-8 distribution in canonical order (see
  [`uc_dist()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)).

- tol:

  Floating-point tolerance on the interval and discriminant tests.

## Value

A list with `ok` (whether Evans 4.2 holds), `ate_lo`, `ate_hi`, and
`b0_range`, `b1_range` (the ranges of \\(P(Y(0) = 0)\\) and \\(P(Y(1) =
0)\\)); the bounds are `NA` when `ok` is `FALSE`.

## Details

These bounds are valid for the UC model but generally not sharp: the UC
identified set can be strictly smaller and need not be an interval (see
[`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_bounds.md)).

## References

Evans, R. J. (2012). Graphical methods for inequality constraints in
marginalized DAGs. *IEEE International Workshop on Machine Learning for
Signal Processing*.
[doi:10.48550/arXiv.1209.2978](https://doi.org/10.48550/arXiv.1209.2978)

## See also

[`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_bounds.md)
for the sharp UC bounds

## Examples

``` r
uc_evans_ate_bounds(uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0))
#> $ok
#> [1] TRUE
#> 
#> $ate_lo
#> [1] -0.8
#> 
#> $ate_hi
#> [1] 0
#> 
#> $b0_range
#> [1] 0.1 0.5
#> 
#> $b1_range
#> [1] 0.5 0.9
#> 
```
