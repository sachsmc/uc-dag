# Symmetries of the binary UC model

The 16 relabelings of \\((X, Y, Z)\\) that map the UC model to itself:
flips of \\(X\\), \\(Y\\) and \\(Z\\) (\\(\mathbb{Z}\_2^3\\)) and the
swap \\(Y \leftrightarrow Z\\).

## Usage

``` r
uc_symmetries()
```

## Value

A list of 16 elements, each a list with

- `pp`: integer permutation of the 8 cells of \\(p\\);

- `pm`: integer permutation of the 16 cells of \\(M\\) (index \\(i +
  4(j - 1)\\) for \\(Z\\)-type \\(i\\) and \\(Y\\)-type \\(j\\));

- `label`: a string `"fx=.,fy=.,fz=.,sw=."` naming the flips and swap.

## Details

Each element acts on distributions through `pp` and on the 16 cells of
the response-type table \\(M = \alpha \beta^\top\\) through `pm`; the
image of a distribution `p` is `p[order(g$pp)]`. The cut table of
[`uc_build_cuts()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_build_cuts.md)
is partitioned into 24 orbits under this group. For the full order-64
relabeling group (adding arm-specific flips of \\(Y\\) and \\(Z\\)), see
[`uc_symmetries_full()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries_full.md).
The result is cached for the session.

## See also

[`uc_symmetries_full()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_symmetries_full.md),
[`uc_build_cuts()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_build_cuts.md)

## Examples

``` r
g <- uc_symmetries()
length(g)
#> [1] 16
g[[2]]$label
#> [1] "fx=0,fy=0,fz=0,sw=1"
p <- uc_dist(0.1, 0.2, 0.05, 0.15, 0.1, 0.1, 0.2, 0.1)
p[order(g[[2]]$pp)]
#> [1] 0.10 0.20 0.10 0.10 0.05 0.15 0.20 0.10
```
