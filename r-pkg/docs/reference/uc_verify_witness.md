# Verify a candidate realization

Checks a pair of response-type distributions \\((\alpha, \beta)\\)
against the cuts and by solving the transport problem directly.

## Usage

``` r
uc_verify_witness(p, alpha, beta, cut_rows = NULL)
```

## Arguments

- p:

  Length-8 distribution in canonical order (see
  [`uc_dist()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)).

- alpha:

  Length-4 distribution of the response function of \\(Z\\) (index
  \\(1 + r(0) + 2 r(1)\\)).

- beta:

  Length-4 distribution of the response function of \\(Y\\).

- cut_rows:

  Rows of
  [`uc_build_cuts()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_build_cuts.md)
  used for `cut_violation`; `NULL` for all 204. The transport LP always
  uses the full model.

## Value

A list with

- `cut_violation`: the largest left-hand side minus right-hand side over
  the cuts in `cut_rows` (\\(\le 0\\) when all hold);

- `lp_l_inf_error`: \\(\max_c \|\hat p_c - p_c\|\\) for the transport
  plan found (`Inf` if verification failed);

- `p_hat`: the distribution induced by that transport plan (`NULL` if
  verification failed);

- `q_x0`: the length-16 vector of \\(P(X = 0 \mid R_Z = i, R_Y = j)\\)
  at index \\(i + 4(j - 1)\\) (0.5 where \\(M\_{ij} = 0\\); `NULL` if
  verification failed).

If `alpha` or `beta` has no positive entry, `cut_violation` and
`lp_l_inf_error` are `Inf` and `p_hat` and `q_x0` are `NULL`. If the
transport LP fails, `lp_l_inf_error` is `Inf` and `p_hat` and `q_x0` are
`NULL`.

## Details

`alpha` and `beta` are clipped at zero and normalized. The transport LP
looks for a split of each cell of \\(M = \alpha \beta^\top\\) between
\\(X = 0\\) and \\(X = 1\\) whose induced distribution `p_hat` is as
close to `p` as possible in the sup norm (solved with
[`lpSolve::lp()`](https://rdrr.io/pkg/lpSolve/man/lp.html)). The pair is
a realization of `p` when `cut_violation <= 0` and `lp_l_inf_error` is
0, both up to floating-point error.

## See also

[`uc_membership_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md),
which returns this verification for its witness.

## Examples

``` r
p <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
v <- uc_verify_witness(p, alpha = c(0.5, 0, 0, 0.5), beta = c(0, 0.9, 0.1, 0))
v$cut_violation
#> [1] 1.110223e-16
v$lp_l_inf_error
#> [1] 0
```
