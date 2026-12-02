# Sihag–Patra–Pan (2026) nonlinear witness \\(W \ge 0\\)

Checks the closed-form necessary condition \\(W \ge 0\\) of Sihag,
Patra, and Pan (2026, Theorem 1) across all 64 symmetric images of `p`
under
[`uc_symmetries_full()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries_full.md).

## Usage

``` r
uc_spp_witness_check(p, tol = 1e-12)
```

## Arguments

- p:

  Length-8 distribution in canonical order (see
  [`uc_dist()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)).

- tol:

  Floating-point tolerance on the interval and discriminant tests.

## Value

A list with

- `ok`: `TRUE` if every symmetric image satisfies Lemma 1 and \\(W \ge
  -\mathrm{tol}\\);

- `value`: the minimum of \\(W\\) over the 64 images in
  [`uc_symmetries_full()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries_full.md)
  (`-Inf` if Lemma 1 fails on some image);

- `symmetry`: the label of the minimizing (or Lemma-1-violating) image
  in
  [`uc_symmetries_full()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries_full.md)
  when `ok` is `FALSE`, or `NULL` when `ok` is `TRUE`.

## Details

For an image `q` in canonical ucbinary order, write \\(s_1 =
q\_{000}\\), \\(s_2 = q\_{010}\\), \\(s_3 = q\_{001}\\), \\(s_4 =
q\_{011}\\), \\(s_5 = q\_{100}\\), \\(s_6 = q\_{110}\\), \\(s_7 =
q\_{101}\\), and \\(s_8 = q\_{111}\\). With \\(R = 1 - s_5 - s_8\\),
\\(D = \sqrt{R^2 - 4 s_5 s_8}\\), \\(M = \max(s_1, s_4)\\), \\(m =
\min(s_1, s_4)\\), and \\(G = s_2 + s_3 + s_6\\), Theorem 1 proves that
every UC distribution satisfies \$\$W = 2 M (R + D - 2 s_7 - 2 m) + G^2
\ge 0,\$\$ and Lemma 1 proves \\(R^2 - 4 s_5 s_8 \ge 0\\).

If \\(R^2 - 4 s_5 s_8 \< -\mathrm{tol}\\) on some image (a Lemma 1
violation, which cannot occur when Evans 4.2 holds), that image's
witness value is `-Inf` and the check returns `ok = FALSE`. Otherwise
`value` is the minimum of \\(W\\) over all 64 images, and `p` is refuted
when `value < -tol`. Like the other closed-form checks, this is a
floating-point (not exact) certificate. Because \\(W\\) is derived from
the full UC model rather than a subset of the 204 cuts,
[`uc_certificate_allowed()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certificate_allowed.md)
permits it in full mode only.

## References

Sihag, S., Patra, P., and Pan, A. K. (2026). Full characterization of
classicality in minimal no-input causal network: A noise-robust witness.
[doi:10.48550/arXiv.2612.00261](https://doi.org/10.48550/arXiv.2612.00261)

## See also

[`uc_evans_bounds()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_evans_bounds.md),
[`uc_k159_poly_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_k159_poly_check.md),
[`uc_antidiag_cross_ratio_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_antidiag_cross_ratio_check.md),
[`uc_certificate_allowed()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certificate_allowed.md),
[`uc_symmetries_full()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries_full.md)

## Examples

``` r
uc_spp_witness_check(uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0))
#> $ok
#> [1] TRUE
#> 
#> $value
#> [1] 0.25
#> 
#> $symmetry
#> NULL
#> 

# A quantum UC non-member passing Evans 4.2 and k159 (theta = 30 deg)
th <- 30 * pi / 180
p_q30 <- uc_dist(
  (1 + sin(2 * th)) / 16, 0.25,
  (1 - sin(2 * th)) / 16, 0.25 * sin(th)^2,
  (1 - sin(2 * th)) / 16, 0.25 * cos(th)^2,
  (1 + sin(2 * th)) / 16, 0.25
)
uc_evans_bounds(p_q30)$ok
#> [1] TRUE
uc_spp_witness_check(p_q30)
#> $ok
#> [1] FALSE
#> 
#> $value
#> [1] -0.01897034
#> 
#> $symmetry
#> [1] "fx=0,fy0=0,fy1=0,fz0=0,fz1=0,sw=0"
#> 
```
