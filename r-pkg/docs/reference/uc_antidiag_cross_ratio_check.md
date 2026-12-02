# Cross-ratio law on the anti-diagonal faces

On a face of the simplex where the four "diagonal" cells \\(p\_{000},
p\_{100}, p\_{011}, p\_{111}\\) are zero and the four anti-diagonal
cells \\(a = p\_{010}\\), \\(b = p\_{001}\\), \\(c = p\_{110}\\), \\(d =
p\_{101}\\) are positive, every UC distribution satisfies \\(ab = cd\\)
(Lean: `antidiag_face_cross_ratio`). The check is applied to all 64
images of `p` under
[`uc_symmetries_full()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries_full.md).

## Usage

``` r
uc_antidiag_cross_ratio_check(p, tol = 1e-10)
```

## Arguments

- p:

  Length-8 distribution in canonical order (see
  [`uc_dist()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)).

- tol:

  Floating-point tolerance on the interval and discriminant tests.

## Value

A list with `ok` and `symmetry`, as for
[`uc_k159_poly_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_k159_poly_check.md).

## Details

The law is derived from the full bilinear model, not from a subset of
the cuts, so it is used as a certificate only in full mode
([`uc_certificate_allowed()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certificate_allowed.md)).
A distribution is treated as lying on the face when the diagonal mass is
at most `tol`, and as violating the law when \\(\|ab - cd\| \>\\) `tol`.

## See also

[`uc_k159_poly_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_k159_poly_check.md),
[`uc_spp_witness_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_spp_witness_check.md),
[`uc_symmetries_full()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries_full.md)

## Examples

``` r
uc_antidiag_cross_ratio_check(uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0))$ok
#> [1] TRUE
uc_antidiag_cross_ratio_check(uc_dist(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0))$ok
#> [1] FALSE
```
