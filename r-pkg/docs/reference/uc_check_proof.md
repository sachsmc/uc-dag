# Replay a rational branch-and-bound refutation

Checks the recorded partition from the root and recomputes each leaf
bound in exact arithmetic. Leaves may be outside the simplices, bounded
by rational evaluation of proposed duals, or require an exact LP
re-solve.

## Usage

``` r
uc_check_proof(proof)
```

## Arguments

- proof:

  The `proof` from
  [`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md)
  with `exact = TRUE` and `return_proof = TRUE`, or one of the
  `exact$proofs` from
  [`uc_ate_confint()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_confint.md)
  with `exact = TRUE`.

## Value

For version 1, a list with `valid` and `distance_lb`. A finite lower
bound is a `bigq`, in the residual units of
[`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md).

For version 2, a list with `valid`; `residual_lb`, a proved lower bound
(`bigq`) on \\2 n\\ KL(\hat p \\\\\\ p)\\, or for the box on `n` times
the total excess over its limits, for the distributions in the claim;
the `cutoff` it exceeds; and the `claim` in words, with rounded numbers.
`residual_lb` is `Inf` if no distribution has such an effect.

## Details

There are two kinds of proof. Version 1, from
[`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md),
is about one given distribution. Version 2, from
[`uc_ate_confint()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_confint.md),
is about all distributions in a region around the observed proportions.
Its claim is: every distribution of the model with an effect in
`ate_range` has \\2 n\\ KL(\hat p \\\\\\ p)\\ above the cut-off, or, for
the box, lies outside the box. The counts, the cut-off (or the box) and
the effect range are part of the proof, in `region` and `ate_range`.
Check that they are the ones you mean. The proof does **not** show that
the region has its nominal coverage.

## Examples

``` r
# \donttest{
b <- uc_ate_confint(c(72, 2, 18, 8, 8, 18, 2, 72), grid_n = 0, exact = TRUE)
uc_check_proof(b$exact$proofs[[1]])[c("valid", "claim")]
#> $valid
#> [1] TRUE
#> 
#> $claim
#> [1] "Every law of the UC model with an effect in [-1, -0.3258390302] has 2 n KL(phat || p) > 15.6, for the counts 72, 2, 18, 8, 8, 18, 2, 72."
#> 
# }
```
