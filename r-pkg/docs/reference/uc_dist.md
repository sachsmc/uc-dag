# Construct a distribution on the binary cube

Validates eight cell probabilities and returns them as a named vector in
the canonical order used throughout the package.

## Usage

``` r
uc_dist(p000, p100, p010, p110, p001, p101, p011, p111, tol = 1e-10)
```

## Arguments

- p000, p100, p010, p110, p001, p101, p011, p111:

  Cell probabilities \\(P(X = x, Y = y, Z = z)\\), named `pxyz`.

- tol:

  Tolerance for negative entries and for the sum differing from 1.

## Value

Numeric vector of length 8 in the canonical order (unnamed: the names
are dropped by the clipping step). An error is raised if the entries are
not a probability distribution.

## Details

Entries in \\(\[-\\)`tol`\\(, 0)\\) are set to zero and the vector is
renormalized to sum to one.

## See also

[`uc_dist_from_array()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist_from_array.md),
[`uc_idx()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_idx.md),
[`uc_membership_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md)

## Examples

``` r
# The anti_45_45 distribution of the vignettes: in the UC model
uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
#> [1] 0.00 0.00 0.45 0.05 0.05 0.45 0.00 0.00
```
