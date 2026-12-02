# Convert a 2 x 2 x 2 array to a distribution vector

Convert a 2 x 2 x 2 array to a distribution vector

## Usage

``` r
uc_dist_from_array(arr, tol = 1e-10)
```

## Arguments

- arr:

  A `2 x 2 x 2` array with `arr[x + 1, y + 1, z + 1]` equal to \\(P(X =
  x, Y = y, Z = z)\\).

- tol:

  Tolerance for negative entries and for the sum differing from 1.

## Value

Numeric vector of length 8 in canonical order, as from
[`uc_dist()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md).

## See also

[`uc_dist()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)

## Examples

``` r
arr <- array(1 / 8, dim = c(2, 2, 2))
uc_dist_from_array(arr)
#> [1] 0.125 0.125 0.125 0.125 0.125 0.125 0.125 0.125
```
