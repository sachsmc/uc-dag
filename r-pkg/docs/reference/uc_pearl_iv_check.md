# Pearl (1995) instrumental-variable inequalities check

Evaluates Pearl's binary instrumental inequalities for instrument
\\(Z\\), treatment \\(X\\), and outcome \\(Y\\): \$\$\max_z P(X = x, Y =
0 \mid Z = z) + \max_z P(X = x, Y = 1 \mid Z = z) \le 1, \quad x \in
\\{0, 1\\}.\$\$ For binary \\((Z, X, Y)\\) with \\(0 \< P(Z = 0) \<
1\\), these two inequalities are necessary and sufficient for membership
in the binary IV marginal model (Bonet 2001), which is the UC model
without the edge \\(X \to Z\\).

## Usage

``` r
uc_pearl_iv_check(p, tol = 1e-12)
```

## Arguments

- p:

  Numeric (or
  [`gmp::bigq`](https://rdrr.io/pkg/gmp/man/bigrational.html))
  probability vector of length 8 in canonical order.

- tol:

  Numerical tolerance for the inequality `<= 1 + tol`.

## Value

A list with:

- `ok`:

  Logical (`NA` if \\(P(Z = 0) = 0\\) or \\(P(Z = 1) = 0\\)).

- `values`:

  Named numeric vector `c(x0 = ..., x1 = ...)` of the two instrumental
  inequality sums.

- `pz`:

  Named numeric vector `c(z0 = ..., z1 = ...)` of marginal probabilities
  of \\(Z\\).

## See also

[`uc_balke_pearl_bounds`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_balke_pearl_bounds.md),
[`uc_membership_check`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md)

## Examples

``` r
# Counterexample p*: interior to the binary IV model (both inequalities = 0.9)
p_star <- uc_dist(0.36, 0.01, 0.09, 0.04, 0.04, 0.09, 0.01, 0.36)
uc_pearl_iv_check(p_star)
#> $ok
#> [1] TRUE
#> 
#> $values
#>  x0  x1 
#> 0.9 0.9 
#> 
#> $pz
#>  z0  z1 
#> 0.5 0.5 
#> 

# p_uc_not_iv: in UC but violates Pearl's IV inequality at X = 1 (4/3 > 1)
p_uc_not_iv <- uc_dist(0.25, 0.25, 0.25, 0, 0, 0, 0, 0.25)
uc_pearl_iv_check(p_uc_not_iv)
#> $ok
#> [1] FALSE
#> 
#> $values
#>        x0        x1 
#> 0.6666667 1.3333333 
#> 
#> $pz
#>   z0   z1 
#> 0.75 0.25 
#> 
```
