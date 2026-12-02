# Closed-form polynomial inequality from orbits 1 and 7

Checks the polynomial inequality `uc_k159_poly` (proved in Lean), a
necessary condition for UC membership obtained by eliminating all latent
parameters from a 5-cut subsystem of orbits 1 and 7. It refutes some
distributions that pass Evans 4.2.

## Usage

``` r
uc_k159_poly_check(p, tol = 1e-12)
```

## Arguments

- p:

  Length-8 distribution in canonical order (see
  [`uc_dist()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)).

- tol:

  Floating-point tolerance on the interval and discriminant tests.

## Value

A list with `ok` (`FALSE` if some symmetric image violates the
inequality) and `symmetry` (the label of the first violating image in
[`uc_symmetries_full()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries_full.md),
or `NULL`).

## Details

Let \\(U\_{141} = p\_{000} + p\_{010} + p\_{100} + p\_{111}\\) and
\\(U\_{143} = p\_{000} + p\_{001} + p\_{100} + p\_{111}\\). In the
regime \\(p\_{101} \> 1/2\\), \\(p\_{110} \> 0\\), \\(U\_{141}(1 -
p\_{101}) \< p\_{101} p\_{110}\\) and \\(U\_{143}(1 - p\_{101}) \<
p\_{101} p\_{110}\\), membership requires \\(p\_{000} p\_{110} \le
U\_{141} U\_{143}\\). The check is applied to all 64 images of `p` under
[`uc_symmetries_full()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries_full.md).
The comparisons use `tol`, so a failure is a floating-point (not exact)
certificate.

## See also

[`uc_antidiag_cross_ratio_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_antidiag_cross_ratio_check.md),
[`uc_spp_witness_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_spp_witness_check.md),
[`uc_certificate_allowed()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certificate_allowed.md),
[`uc_symmetries_full()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries_full.md)

## Examples

``` r
p_k159 <- uc_dist(1/50, 0, 0, 1/40, 0, 3/5, 71/200, 0)
uc_evans_bounds(p_k159)$ok   # passes Evans 4.2 ...
#> [1] TRUE
uc_k159_poly_check(p_k159)   # ... but is refuted here
#> $ok
#> [1] FALSE
#> 
#> $symmetry
#> [1] "fx=0,fy0=0,fy1=0,fz0=0,fz1=0,sw=0"
#> 
```
