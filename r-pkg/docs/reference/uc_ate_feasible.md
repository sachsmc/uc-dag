# Is a given ATE value compatible with the model?

Checks a single effect value, with status `"feasible"`, `"infeasible"`,
or `"unknown"`. The default positive verdict uses a witness within
`tol_member` of the observed law and the requested effect. Exact mode
requires a rational witness of both the law and the effect for a
positive verdict. A query can remain unknown within budget.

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
  escalate_time = 300,
  return_proof = FALSE
)
```

## Arguments

- p:

  Length-8 distribution in canonical order: a numeric vector (for
  example from
  [`uc_dist()`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist.md)),
  or a gmp::bigq vector for an exact rational distribution.

- delta:

  A single finite numeric or
  [`gmp::bigq`](https://rdrr.io/pkg/gmp/man/bigrational.html) effect
  value. Pass a rational value to specify the exact target in exact
  mode.

- mode:

  `"full"`, `"relaxation_126"`, `"decoupled_104"` or `"custom"`.

- n_restarts:

  Number of Nelder-Mead restarts in the heuristic witness search.

- seed:

  Random seed for the restarts.

- cut_rows:

  Rows of
  [`uc_build_cuts()`](https://sachsmc.github.io/uc-dag/r/reference/uc_build_cuts.md)
  for `mode = "custom"`.

- pure:

  If `TRUE`, use only the cuts themselves: Evans 4.2 (which is orbit 1)
  is still applied when allowed, but not `uc_k159_poly`, the cross-ratio
  law, or the Sihag–Patra–Pan witness
  ([`uc_spp_witness_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_spp_witness_check.md)).

- certify:

  If `TRUE`, run
  [`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md)
  when the heuristic finds no witness; if `FALSE`, report `"unknown"`
  instead.

- exact:

  If `TRUE`, skip the fast closed-form checks and verify every
  branch-and-bound pruning bound in
  [`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md)
  in exact rational arithmetic (for boxes whose floating-point LP bound
  exceeds `tol_prune`), making refutation (`"non_member"` / `"fails"` /
  `"infeasible"`) a rigorous proof for the exact rational `p` (a
  gmp::bigq `p` is used as given). Positive verdicts (`"member"` /
  `"passes"` / `"feasible"`) are still witnessed in floating point to
  within L1 tolerance `tol_member` (default `1e-10`), so a non-UC
  distribution within `tol_member` of the model can still return a
  positive verdict under `exact = TRUE` unless `require_exact_witness`
  is also set. A double `p` is read as the rational law with exactly its
  binary64 values; the first such call in a session warns (see
  [`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md)).

- max_nodes:

  Maximum box expansions per branch-and-bound stage.

- time_limit:

  Shared elapsed-time budget in seconds, including the heuristic and
  escalation. An individual solver call can finish later.

- tol_member:

  A candidate is accepted as a witness when its a posteriori residual is
  at most this.

- tol_prune:

  Pruning threshold of
  [`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md)
  in floating-point mode.

- escalate:

  If `TRUE`, retry an `"unknown"` result once in exact mode with
  `tol_prune = 1e-11`.

- escalate_nodes, escalate_time:

  Budget (nodes, seconds) of the escalated run, further limited by
  `max_nodes` and the time remaining.

- return_proof:

  Retain a replayable certificate for a rational branch-and-bound
  refutation, including after escalation.

## Value

A list with `status`, `feasible`, `delta`, `certificate`, `stage`,
`evidence`, `exact_target`, `proof`, and witness and budget details.
`rational_witness` holds the exact witness when available.

## References

Sihag, S., Patra, P., and Pan, A. K. (2026). Full characterization of
classicality in minimal no-input causal network: A noise-robust witness.
[doi:10.48550/arXiv.2612.00261](https://doi.org/10.48550/arXiv.2612.00261)

## See also

[`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bounds.md),
[`uc_ate_gap_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_gap_certify.md)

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
