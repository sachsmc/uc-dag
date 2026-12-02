# Index of a cell of the binary cube

Position of \\(P(X = x, Y = y, Z = z)\\) in the canonical length-8
distribution vector.

## Usage

``` r
uc_idx(x, y, z)
```

## Arguments

- x, y, z:

  Values in {0, 1}; vectors are recycled.

## Value

Integer vector of indices in `1:8`.

## Details

The canonical order is `p000, p100, p010, p110, p001, p101, p011, p111`
(\\(x\\) varies fastest), so the index is \\(1 + x + 2y + 4z\\).

## See also

[`uc_dist()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)

## Examples

``` r
uc_idx(0, 0, 0)
#> [1] 1
uc_idx(1, 0, 1)
#> [1] 6
p <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
p[uc_idx(0, 1, 0)]  # P(X = 0, Y = 1, Z = 0)
#> [1] 0.45
```
