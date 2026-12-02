# Full order-64 relabeling group of the binary UC model

The 64 relabelings of \\((X, Y, Z)\\) that map the binary UC model to
itself: a global flip of \\(X\\), arm-specific flips of \\(Y\\) (when
\\(X = 0\\) and/or when \\(X = 1\\)) and of \\(Z\\) (when \\(X = 0\\)
and/or when \\(X = 1\\)), and the swap \\(Y \leftrightarrow Z\\).

## Usage

``` r
uc_symmetries_full()
```

## Value

A list of 64 elements, each a list with

- `pp`: integer permutation of the 8 cells of \\(p\\);

- `pm`: integer permutation of the 16 cells of \\(M\\) (index \\(i +
  4(j - 1)\\) for \\(Z\\)-type \\(i\\) and \\(Y\\)-type \\(j\\));

- `label`: a string `"fx=.,fy0=.,fy1=.,fz0=.,fz1=.,sw=."` naming the
  \\(X\\)-flip, per-arm \\(Y\\)- and \\(Z\\)-flips, and \\(Y
  \leftrightarrow Z\\) swap.

## Details

On response functions \\(r = (r(0), r(1))\\), flipping \\(Y\\) in arm
\\(X = 0\\) acts as \\((r(0), r(1)) \mapsto (1 - r(0), r(1))\\) (and
analogously for \\(X = 1\\) and for \\(Z\\)), followed by swapping the
two arms when \\(X\\) is flipped and swapping \\(Y \leftrightarrow Z\\)
when `sw = 1`. This order-64 group contains
[`uc_symmetries()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries.md)
as the index-4 global-relabeling subgroup (`fy0 = fy1`, `fz0 = fz1`),
preserves the 256 Hall cuts and the 204 facets of
[`uc_build_cuts()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_build_cuts.md)
(partitioning the 204 facets into the 12 classes `class12`), and maps UC
distributions to UC distributions.

Each element uses the same `pp` / `pm` conventions as
[`uc_symmetries()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries.md):
the image of a distribution `p` is `p[order(g$pp)]`, and the image of a
cut row `(Prow, Mrow)` is `(Prow[order(g$pp)], Mrow[order(g$pm)])`. The
result is cached for the session.

## See also

[`uc_symmetries()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries.md),
[`uc_build_cuts()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_build_cuts.md),
[`uc_k159_poly_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_k159_poly_check.md),
[`uc_antidiag_cross_ratio_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_antidiag_cross_ratio_check.md),
[`uc_spp_witness_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_spp_witness_check.md)

## Examples

``` r
g <- uc_symmetries_full()
length(g)
#> [1] 64
g[[2]]$label
#> [1] "fx=0,fy0=0,fy1=0,fz0=0,fz1=0,sw=1"
p <- uc_dist(0.1, 0.2, 0.05, 0.15, 0.1, 0.1, 0.2, 0.1)
p[order(g[[2]]$pp)]
#> [1] 0.10 0.20 0.10 0.10 0.05 0.15 0.20 0.10
```
