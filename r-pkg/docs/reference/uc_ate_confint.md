# Confidence set for the average treatment effect

Turns the counts of a sample of \\(X, Y, Z)\\ into a set of effects that
contains the true average treatment effect \\P(Y(1) = 1) - P(Y(0) = 1)\\
with probability at least `level`, if the graph is right. The set can
have gaps.

## Usage

``` r
uc_ate_confint(
  counts,
  level = 0.95,
  region = c("lr", "lr_chisq", "lr_finite", "box"),
  model = c("uc", "iv", "none"),
  grid_n = 21L,
  gap_tol = 0.005,
  max_nodes = 4000L,
  time_limit = Inf,
  exact = FALSE
)

# S3 method for class 'uc_ate_confint'
print(x, digits = 3L, ...)
```

## Arguments

- counts:

  Eight counts in the canonical order, or a `2 x 2 x 2` table, as in
  [`uc_confidence_region()`](https://sachsmc.github.io/uc-dag/r/reference/uc_confidence_region.md).
  Proportions are not accepted.

- level:

  Confidence level, a number between 0 and 1.

- region:

  Type of confidence region for \\p\\; the `method` of
  [`uc_confidence_region()`](https://sachsmc.github.io/uc-dag/r/reference/uc_confidence_region.md).

- model:

  `"uc"`: the unrelated confounding graph. `"iv"`: the same graph
  without the edge from \\X\\ to \\Z\\, so that \\Z\\ is an instrumental
  variable. `"none"`: no assumptions (Manski's bounds). All three use
  the same region, so their sets can be compared.

- grid_n:

  Number of effects tested for gaps, including the two ends. With fewer
  than 3 the function does not look for gaps.

- gap_tol:

  Target precision of the ends of the interval and of the gaps. Values
  below 0.001 can be out of reach.

- max_nodes:

  Largest number of nodes for each search. There is one search per end
  and one per effect or interval tested for gaps.

- time_limit:

  Time limit in seconds for the whole call. It is checked between linear
  programs. Results can then depend on the speed of the computer.

- exact:

  If `TRUE`, also prove the result in rational arithmetic; see Proofs.
  This usually takes a few seconds more, with a gap up to about half a
  minute, and longer in hard cases. With a `time_limit`, half of the
  time is kept for the proofs. `max_nodes` also limits each attempt at a
  proof.

- x:

  A result of `uc_ate_confint()`.

- digits:

  Number of decimals.

- ...:

  Not used.

## Value

A list of class `"uc_ate_confint"` with

- `status`: `"ok"` if some distribution in the region fits the model;
  `"model_rejected"` if the search showed that none does; `"unresolved"`
  if the search stopped before it could tell;

- `interval`: the smallest and largest effect, as outer bounds; `NA` if
  the model is rejected. It is also valid if the search did not finish;

- `set`: a matrix with one row for each piece of the set, that is,
  `interval` without the gaps. It has no rows if the model is rejected;

- `gaps`: a matrix with one row for each gap;

- `estimate`: the bounds for the observed proportions, without sampling
  error, to within 0.001. They are `NA` if the proportions do not fit
  the model. Sampling error alone can cause that, so it does not reject
  the model;

- `estimate_note`: a remark on `estimate`, or `NULL`;

- `complete`: `TRUE` if all searches for `interval` and `gaps` finished.
  An `"ok"` result can be incomplete;

- `finished`: the same for each part (`lower`, `upper`, `gaps`);

- `grid`: the effects tested for gaps, each `"allowed"`, `"excluded"` or
  `"unresolved"`;

- `region`: the confidence region for \\p\\, with its cut-off;

- `model`, `level`, `n`, `gap_tol`, `call`;

- `exact`, only with `exact = TRUE`: what was proved. A list with
  `rejected` (`TRUE` if the proofs exclude all effects, which rejects
  the model), `interval`, `set` and `gaps` (as above, but resting on the
  proofs alone), `excluded` (a matrix with one range of effects for each
  proof), `proofs` (in the same order, for
  [`uc_check_proof()`](https://sachsmc.github.io/uc-dag/r/reference/uc_check_proof.md))
  and `complete` (`TRUE` if the interval and every gap were proved to
  within `gap_tol` of the floating-point result, or the rejection was
  proved). The end points are exact as binary numbers. An end at -1 or 1
  needs no proof.

## Details

The function builds a confidence region for the distribution \\p\\ of
\\(X, Y, Z)\\
([`uc_confidence_region()`](https://sachsmc.github.io/uc-dag/r/reference/uc_confidence_region.md)).
An effect is in the set if the model allows it for **some** \\p\\ in the
region. So whenever the region contains the true \\p\\, the set contains
every effect compatible with that \\p\\. The confidence level therefore
holds for the true effect, the whole identified set and all reported
gaps at the same time. Song et al. (2024, Section 6) use this method for
the instrumental variable model.

## Methods (by generic)

- `print(uc_ate_confint)`: Prints a summary in words. The ends of the
  set are rounded outwards.

## Assumptions

The counts must come from a **simple random sample**. Do not use this
function for clustered, weighted or stratified data: the level does not
hold there. With positively correlated observations the set is too
small.

The level is that of the region. For `region = "lr"` it rests on a
numerical search and not on a proof; `"lr_finite"` and `"box"` have a
proof. See
[`uc_confidence_region()`](https://sachsmc.github.io/uc-dag/r/reference/uc_confidence_region.md).

The sets are **conservative**. In simulations with 11 distributions and
samples of 50 to 2,000, sets with a nominal level of 95% and the smaller
`"lr_chisq"` cut-off contained the whole identified set in about 99.9%
of the samples.

## Checking the model

If no distribution in the region fits the graph, the set is empty. This
rejects the graph at significance level `1 - level`, and `status` is
`"model_rejected"`. The check is weak. A set that is not empty is **no
evidence for the graph**, and if the graph is wrong the set can be
narrow and wrong.

## Computation

With `exact = FALSE` all results are computed in floating point; they
are not proofs. The ends of `interval` are outer bounds from a
branch-and-bound search. A search that stops early gives a wider
interval, never a narrower one, and `complete` is then `FALSE`.

For the `"uc"` model the function looks for gaps on a grid of `grid_n`
effects. Neighbouring grid points that are excluded are then tested as
one interval, and a gap is reported only if the whole interval is
excluded. The ends of a gap are moved outwards until they are within
`gap_tol` of an effect in the set. **The grid can miss gaps** that are
narrower than its spacing. Missing a gap makes the set larger, which
does not affect the confidence level. For `"iv"` the function does not
look for gaps. For `"none"` there are none.

Most data sets take a few seconds. Samples with a gap take about half a
minute to two minutes, and a few hard data sets take longer. Set a
`time_limit`, or use `grid_n = 0` if only the interval is needed.

## Proofs

With `exact = TRUE` the function also tries to prove the result in
rational arithmetic. The floating-point results only say what to prove.
Each proof is about one range of effects outside the set. It shows that
**every distribution of the model with an effect in that range has** \\2
n\\ KL(\hat p \\\\\\ p)\\ **above the cut-off**, so that it is not in
the region (for `"box"`: that it is outside the box). To do so the proof
replaces the likelihood region by a slightly larger one, bounded by
tangents with rational coefficients. What is excluded for the larger
region is excluded for the region itself.

This is a statement about the region with the given counts and the given
cut-off (or limits of the box), read as exact binary numbers. It is
**not** a statement about the confidence level. In particular, no proof
covers the numerical search behind the `"lr"` cut-off, the chi-square
approximation behind `"lr_chisq"`, the rounding errors in any computed
cut-off or limit, or the assumption of simple random sampling. Nor is it
proved that the effects in the set are attained.

The proved set is a little larger than the floating-point one, usually
by a tenth of `gap_tol` at each end. If a proof does not finish, wider
margins are tried. A gap whose proof does not finish is left out. Check
the proofs with
[`uc_check_proof()`](https://sachsmc.github.io/uc-dag/r/reference/uc_check_proof.md).

## References

Song, Y., Guo, F. R., Chan, K. C. G. and Richardson, T. S. (2024). The
categorical instrumental variable model: Characterization, partial
identification, and statistical inference.
[doi:10.48550/arXiv.2405.09510](https://doi.org/10.48550/arXiv.2405.09510)

Manski, C. F. (1990). Nonparametric bounds on treatment effects.
*American Economic Review*, 80, 319–323.

## See also

[`vignette("confidence-bounds", package = "ucbinary")`](https://sachsmc.github.io/uc-dag/r/articles/confidence-bounds.md)
for an introduction with examples;
[`uc_confidence_region()`](https://sachsmc.github.io/uc-dag/r/reference/uc_confidence_region.md)
for the regions;
[`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bounds.md)
for the bounds when \\p\\ is known

## Examples

``` r
counts <- c(72, 2, 18, 8, 8, 18, 2, 72)
uc_ate_confint(counts, grid_n = 0)
#> 95% confidence set for the average treatment effect of X on Y
#> Model: the unrelated confounding (UC) graph. Sample size: n = 200.
#> Region for p: "lr", cut-off 15.60.
#> 
#> Interval: [-0.326, 0.895]
#> Estimated bounds, without sampling error: [-0.200, 0.800]
#> 
#> Gaps were not looked for.
#> A set that is not empty is no evidence for the model.
uc_ate_confint(counts, model = "none")$interval
#>      lower      upper 
#> -0.3253197  0.8948992 

# Data that reject the instrumental variable model
uc_ate_confint(c(250, 250, 250, 0, 0, 0, 0, 250), model = "iv")
#> 95% confidence set for the average treatment effect of X on Y
#> Model: the instrumental variable (IV) model. Sample size: n = 1,000.
#> Region for p: "lr", cut-off 15.60.
#> 
#> The set is empty: no distribution in the region fits the instrumental
#>   variable (IV) model. The data reject it at the 5% level.

# \donttest{
# A gap: effects around -0.5 are ruled out
b <- uc_ate_confint(5000 * c(.01, .01, .44, .04, .04, .44, .01, .01), exact = TRUE)
b
#> 95% confidence set for the average treatment effect of X on Y
#> Model: the unrelated confounding (UC) graph. Sample size: n = 5,000.
#> Region for p: "lr", cut-off 15.60.
#> 
#> Interval: [-0.875, 0.035]
#> Gap (effects ruled out): between -0.707 and -0.355
#> Confidence set: [-0.875, -0.707] or [-0.355, 0.035]
#> Estimated bounds, without sampling error: [-0.842, 0.023]
#> Proved in rational arithmetic: for every distribution in the region
#>   that fits the unrelated confounding (UC) graph, the effect is in
#>   [-0.875, -0.707] or [-0.356, 0.035].
#> 
#> Gaps were looked for on a grid of 21 effects, which can miss others.
#> A set that is not empty is no evidence for the model.
sapply(b$exact$proofs, function(p) uc_check_proof(p)$valid)
#> [1] TRUE TRUE TRUE
# }
```
