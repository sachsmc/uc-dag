# Confidence region for the eight cell probabilities

Turns the counts of a sample of \\(X, Y, Z)\\ into a region that
contains the distribution \\p\\ they were drawn from with probability at
least `level` (see Methods for how far each method guarantees this).

## Usage

``` r
uc_confidence_region(
  counts,
  level = 0.95,
  method = c("lr", "lr_chisq", "lr_finite", "box")
)
```

## Arguments

- counts:

  Eight non-negative whole numbers in the canonical order
  `p000, p100, p010, p110, p001, p101, p011, p111` (\\x\\ varies
  fastest), or a `2 x 2 x 2` table indexed `[x, y, z]`, with the levels
  of each variable in the order 0, 1. Proportions are not accepted,
  because the region depends on the sample size.

- level:

  Confidence level, a number between 0 and 1.

- method:

  The type of region; see Methods.

## Value

A list of class `"uc_confidence_region"` with

- `counts`, `n`, `phat`: the counts, their sum, and the proportions;

- `level`;

- `method`: the method used, `"lr_finite"` if `"lr"` was requested
  outside its table;

- `critical_value`: the cut-off \\c\\ on the scale \\2 n\\ KL\\, or `NA`
  for the box;

- `G`, `g`: rows with \\G p \le g\\ for every \\p\\ in the region.
  Together with \\\sum p = 1\\ they describe the box exactly. For the
  likelihood regions they give the range of each cell, which only
  encloses the region.

## Details

The counts must come from a **simple random sample**: \\n\\ independent
draws from one distribution \\p\\, so that they are multinomial. The
coverage does not hold for clustered, weighted or stratified samples.
With positively correlated observations the region is too small.

## Methods

The first three methods use the likelihood region \\\\p : 2 n\\ KL(\hat
p \\\\\\ p) \le c\\\\, where \\\hat p\\ are the observed proportions.
They differ in \\c\\.

- `"lr"` (default): the smallest cut-off found for which the coverage is
  at least `level` for every \\p\\, plus a small margin; about 15.6 at
  the 95% level. For a given \\p\\ the coverage was computed by an exact
  summation in floating point, but the least favourable \\p\\ comes from
  a **numerical search, not from a proof**. The table covers levels
  0.90, 0.95 and 0.99 and a grid of sample sizes from 10 to 100,000.
  Between two sample sizes the larger cut-off is used. For other levels
  or sample sizes the function uses `"lr_finite"` and says so in a
  message.

- `"lr_chisq"`: the usual chi-square quantile with 7 degrees of freedom,
  14.07 at the 95% level. This is correct for a fixed \\p\\ and large
  \\n\\, but not uniformly. When most expected counts are near 3 the
  region can miss \\p\\ too often: at the 95% level its coverage falls
  to about 92%, however large \\n\\ is.

- `"lr_finite"`: the critical value of Guo and Richardson (2021, Theorem
  2). Its coverage is proved for every \\n\\ and \\p\\. It is
  conservative: at the 95% level the cut-off is about 23 for \\n = 20\\
  and about 31 for large \\n\\, where margins are about 1.4 times those
  of `"lr"`.

- `"box"`: a Clopper-Pearson interval for each cell with error
  `(1 - level) / 8`. Its coverage is proved for every \\n\\ and \\p\\
  (exact binomial intervals and the Bonferroni inequality).

All cut-offs and end points are computed in floating point.

## References

Guo, F. R. and Richardson, T. S. (2021). Chernoff-type concentration of
empirical probabilities in relative entropy. *IEEE Transactions on
Information Theory*, 67, 549–558.
[doi:10.1109/TIT.2020.3034539](https://doi.org/10.1109/TIT.2020.3034539)
([doi:10.48550/arXiv.2003.08614](https://doi.org/10.48550/arXiv.2003.08614)
)

Clopper, C. J. and Pearson, E. S. (1934). The use of confidence or
fiducial limits illustrated in the case of the binomial. *Biometrika*,
26, 404–413.

## See also

[`uc_dist()`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist.md)
for the order of the cells

## Examples

``` r
counts <- c(72, 2, 18, 8, 8, 18, 2, 72)
r <- uc_confidence_region(counts)
r$critical_value
#> [1] 15.6
cbind(lower = -r$g[9:16], phat = r$phat, upper = r$g[1:8])
#>             lower phat      upper
#> p000 2.355276e-01 0.36 0.49869213
#> p100 7.540112e-05 0.01 0.06624699
#> p010 3.087706e-02 0.09 0.19048543
#> p110 6.647368e-03 0.04 0.11922431
#> p001 6.647368e-03 0.04 0.11922431
#> p101 3.087706e-02 0.09 0.19048543
#> p011 7.540112e-05 0.01 0.06624699
#> p111 2.355276e-01 0.36 0.49869213

# Clopper-Pearson box
b <- uc_confidence_region(counts, method = "box")
cbind(lower = -b$g[9:16], upper = b$g[1:8])
#>             lower      upper
#> [1,] 0.2695010118 0.45811739
#> [2,] 0.0004070313 0.04830531
#> [3,] 0.0436053179 0.15915946
#> [4,] 0.0120070308 0.09403285
#> [5,] 0.0120070308 0.09403285
#> [6,] 0.0436053179 0.15915946
#> [7,] 0.0004070313 0.04830531
#> [8,] 0.2695010118 0.45811739
```
