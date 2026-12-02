# ATE of a response-type distribution

The average treatment effect of \\(X\\) on \\(Y\\), \\(P(Y(1) = 1) -
P(Y(0) = 1)\\), as a function of the distribution \\(\beta\\) of the
response function of \\(Y\\).

## Usage

``` r
uc_ate_from_beta(beta)
```

## Arguments

- beta:

  Length-4 distribution of the response function of \\(Y\\).

## Value

The ATE, a number in \\(\[-1, 1\]\\).

## Details

With \\(\beta\\) indexed by \\(1 + r(0) + 2 r(1)\\), \\(P(Y(1) = 1) =
\beta_3 + \beta_4\\) and \\(P(Y(0) = 1) = \beta_2 + \beta_4\\), so the
ATE is \\(\beta_3 - \beta_2\\): the probability that treatment helps
minus the probability that it hurts.

## See also

[`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_bounds.md)

## Examples

``` r
uc_ate_from_beta(c(0.1, 0.2, 0.6, 0.1))
#> [1] 0.4
```
