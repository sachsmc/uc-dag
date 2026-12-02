# Sample distributions from the UC model

Draws structural models with the UC graph and returns the distributions
they induce, together with the true response-type distributions and ATE.
Useful as test cases that are members of the model by construction.

## Usage

``` r
uc_sample_true(n = 1L, alpha_shape = 0.2, seed = NULL)
```

## Arguments

- n:

  Number of draws.

- alpha_shape:

  Dirichlet concentration for \\(\alpha\\) and \\(\beta\\).

- seed:

  Optional seed passed to
  [`set.seed()`](https://rdrr.io/r/base/Random.html) (this changes the
  global random number stream).

## Value

For `n = 1`, a list with `p` (named length-8 distribution), `alpha`,
`beta` (length-4 response-type distributions) and `ate` (the true ATE,
`beta[3] - beta[2]`). For `n > 1`, a list of `n` such lists.

## Details

For each draw, \\(\alpha\\) and \\(\beta\\) are Dirichlet(`alpha_shape`)
(small shapes give sparse, near-boundary distributions) and the
probabilities \\(P(X = 0 \mid R_Z, R_Y)\\) are independent uniforms.

## See also

[`uc_membership_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md),
[`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_bounds.md)

## Examples

``` r
d <- uc_sample_true(1, seed = 1)
d$p
#>         p000         p100         p010         p110         p001         p101 
#> 0.5535114421 0.0006696216 0.0068870156 0.0113730542 0.1257662296 0.0072513679 
#>         p011         p111 
#> 0.0010575868 0.2934836822 
d$ate
#> [1] 0.9689604
```
