# Manski (1990) no-assumption ATE bounds

Computes the sharp no-assumption (merged-model) lower and upper bounds
on the average treatment effect \\(P(Y(1) = 1) - P(Y(0) = 1)\\) for a
binary distribution `p` on \\((X, Y, Z)\\).

## Usage

``` r
uc_manski_ate_bounds(p)
```

## Arguments

- p:

  Numeric (or
  [`gmp::bigq`](https://rdrr.io/pkg/gmp/man/bigrational.html))
  probability vector of length 8 in canonical order.

## Value

A list with components `ate_lo` and `ate_hi`.

## Details

In the merged model (where \\(U_1\\) and \\(U_2\\) are collapsed into a
single unrestricted latent variable \\(U\\)), \\(Z\\) carries no
identifying information for the ATE and the sharp interval is \\(\[-P(X
= 0, Y = 1) - P(X = 1, Y = 0),\\; P(X = 0, Y = 0) + P(X = 1, Y =
1)\]\\).

## See also

[`uc_evans_ate_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_evans_ate_bounds.md),
[`uc_ate_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_bounds.md),
[`uc_balke_pearl_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_balke_pearl_bounds.md)

## Examples

``` r
p_star <- uc_dist(0.36, 0.01, 0.09, 0.04, 0.04, 0.09, 0.01, 0.36)
uc_manski_ate_bounds(p_star)
#> $ate_lo
#> [1] -0.2
#> 
#> $ate_hi
#> [1] 0.8
#> 
```
