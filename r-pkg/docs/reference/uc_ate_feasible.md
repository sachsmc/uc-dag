# Is a given ATE value compatible with the model?

Decides whether some UC realization of `p` (or of a relaxation) has ATE
exactly `delta`.

## Usage

``` r
uc_ate_feasible(
  p,
  delta,
  mode = c("full", "relaxation_126", "decoupled_104", "custom"),
  n_restarts = 25L,
  seed = 42L,
  cut_rows = NULL,
  pure = FALSE,
  certify = TRUE,
  exact = FALSE,
  max_nodes = 20000L,
  time_limit = Inf,
  tol_member = 1e-10,
  tol_prune = 1e-07,
  escalate = TRUE,
  escalate_nodes = 5000L,
  escalate_time = 300
)
```

## Arguments

- p:

  Length-8 distribution in canonical order: a numeric vector (for
  example from
  [`uc_dist()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_dist.md)),
  or a gmp::bigq vector for an exact rational distribution.

- delta:

  The ATE value to test, in \\(\[-1, 1\]\\).

- mode:

  `"full"`, `"relaxation_126"`, `"decoupled_104"` or `"custom"`, as in
  [`uc_membership_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md).

- n_restarts:

  Number of Nelder-Mead restarts in the heuristic witness search.

- seed:

  Random seed for the restarts.

- cut_rows:

  Rows of
  [`uc_build_cuts()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_build_cuts.md)
  for `mode = "custom"`.

- pure:

  If `TRUE`, use only the cuts themselves: Evans 4.2 (which is orbit 1)
  is still applied when allowed, but not `uc_k159_poly`, the cross-ratio
  law, or the Sihag–Patra–Pan witness
  ([`uc_spp_witness_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_spp_witness_check.md)).

- certify:

  If `TRUE`, run
  [`uc_certify()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certify.md)
  when the heuristic finds no witness; if `FALSE`, report `"unknown"`
  instead.

- exact:

  If `TRUE`, skip the floating-point closed-form certificates and verify
  every branch-and-bound pruning bound in
  [`uc_certify()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certify.md)
  in exact rational arithmetic (for boxes whose floating-point LP bound
  exceeds `tol_prune`), making refutation (`"non_member"` / `"fails"` /
  `"infeasible"`) a rigorous proof for the exact rational `p` (a
  gmp::bigq `p` is used as given). Positive verdicts (`"member"` /
  `"passes"` / `"feasible"`) are still witnessed in floating point to
  within L1 tolerance `tol_member` (default `1e-10`), so a non-UC
  distribution within `tol_member` of the model can still return a
  positive verdict under `exact = TRUE`.

- max_nodes, time_limit:

  Budget for
  [`uc_certify()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certify.md).

- tol_member:

  A candidate is accepted as a witness when its a posteriori residual is
  at most this.

- tol_prune:

  Pruning threshold of
  [`uc_certify()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certify.md)
  in floating-point mode.

- escalate:

  If `TRUE`, retry an `"unknown"` result once in exact mode with
  `tol_prune = 1e-11`.

- escalate_nodes, escalate_time:

  Budget (nodes, seconds) of the escalated run.

## Value

A list with

- `status`: `"feasible"`, `"infeasible"` or `"unknown"`;

- `feasible`: `TRUE`, `FALSE` or `NA`;

- `delta`: the argument;

- `certificate`, `stage`, `margin`, `alpha`, `beta`, `verification`,
  `distance_lb`, `budget`: as in
  [`uc_membership_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md)
  (`certificate` may also be `"evans"` with stage `"evans_ate_bounds"`
  when `delta` is outside the Evans ATE interval);

- `ate_witness`: the ATE of the witness, or `NA`.

## Details

The stages parallel
[`uc_membership_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_membership_check.md):
closed-form certificates
([`uc_evans_bounds()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_evans_bounds.md),
[`uc_k159_poly_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_k159_poly_check.md),
[`uc_antidiag_cross_ratio_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_antidiag_cross_ratio_check.md),
[`uc_spp_witness_check()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_spp_witness_check.md))
and the Evans 4.2 interval for the ATE (when
[`uc_certificate_allowed()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certificate_allowed.md)
permits them for the mode and `pure = FALSE`), a heuristic witness
search with \\(P(Y(1) = 0) = P(Y(0) = 0) - \delta\\) imposed (Lean:
`inUCModelATE_iff_4d_t_eliminated`), and then, if `certify = TRUE`,
[`uc_certify()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certify.md)
restricted to realizations with ATE `delta`, with the same escalation to
exact arithmetic. A witness must have ATE within `tol_member` of
`delta`. `"infeasible"` from the branch-and-bound carries the same
guarantee as `"non_member"` in
[`uc_certify()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_certify.md):
rigorous with certificate `"bnb_exact"`, floating-point with `"bnb"`.

## References

Sihag, S., Patra, P., and Pan, A. K. (2026). Full characterization of
classicality in minimal no-input causal network: A noise-robust witness.
[doi:10.48550/arXiv.2612.00261](https://doi.org/10.48550/arXiv.2612.00261)

## See also

[`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_bounds.md),
[`uc_ate_gap_certify()`](https://sachsmc.github.io/uc-dag-hermes/reference/uc_ate_gap_certify.md)

## Examples

``` r
p4545 <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
uc_ate_feasible(p4545, 0)$status
#> [1] "feasible"
uc_ate_feasible(p4545, -0.4)[c("status", "certificate")]
#> $status
#> [1] "infeasible"
#> 
#> $certificate
#> [1] "bnb"
#> 
```
