# Certified UC membership check

Decides whether a distribution of three binary variables is compatible
with the unrelated confounding graph (or with a relaxation of it), with
a certificate for the answer. This is the recommended entry point.

## Usage

``` r
uc_membership_check(
  p,
  mode = c("full", "relaxation_126", "decoupled_104", "evans_only", "custom"),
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
  return_proof = FALSE,
  require_exact_witness = FALSE
)
```

## Arguments

- p:

  Length-8 distribution in canonical order: a numeric vector (for
  example from
  [`uc_dist()`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist.md)),
  or a gmp::bigq vector for an exact rational distribution.

- mode:

  `"full"` (UC membership), or a relaxation: `"relaxation_126"` (the
  nine decoupled orbits plus orbits 24, 17, 14 and 21; 126 cuts),
  `"decoupled_104"` (the nine decoupled orbits; 104 cuts),
  `"evans_only"` (orbit 1, which is Evans's Theorem 4.2; decided in
  closed form), or `"custom"` (the cuts in `cut_rows`).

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

- require_exact_witness:

  With `exact = TRUE`, require a rational witness for a positive
  verdict.

## Value

A list with

- `status`: `"member"`, `"non_member"` or `"unknown"` in full mode;
  `"passes"`, `"fails"` or `"unknown"` for relaxations;

- `in_uc` (full mode only): `TRUE`, `FALSE` or `NA`;

- `certificate`: `"witness"`, `"rational_witness"`, `"bnb"`,
  `"bnb_exact"`, `"evans"`, `"k159"`, `"cross_ratio"`, `"spp_w"`, or
  `NA` when unknown;

- `stage`: a label of the deciding stage, such as `"witness:full"`,
  `"bnb_exact:full"`, `"evans_4.2"`, `"uc_k159_poly:<symmetry>"`,
  `"antidiag_cross_ratio:<symmetry>"`, `"spp_witness:<symmetry>"`, or
  `"heuristic_only:full"`;

- `margin`: the best merit of the heuristic search (non-negative when it
  found a point satisfying the cuts);

- `alpha`, `beta`: the witness, if any;

- `evidence`: the guarantee of the verdict, such as
  `"rational_refutation"`, `"floating_point_refutation"` or
  `"witness_within_tolerance"`;

- `exact_target`, `rational_witness`, `proof`: the rational target and
  any requested proof or exact witness available for it;

- `verification`:
  [`uc_verify_witness()`](https://sachsmc.github.io/uc-dag/r/reference/uc_verify_witness.md)
  applied to the witness, if any;

- `distance_lb`: lower bound on the residual for a branch-and-bound
  non-member (see
  [`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md)),
  otherwise `NA`;

- `budget`: the budget record of
  [`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md),
  or `NULL` if it was not run;

- `mode`: the mode.

## Details

The check runs in three stages and stops at the first that settles the
question:

1.  **Closed-form certificates**
    ([`uc_evans_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_evans_bounds.md),
    [`uc_k159_poly_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_k159_poly_check.md),
    [`uc_antidiag_cross_ratio_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_antidiag_cross_ratio_check.md),
    [`uc_spp_witness_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_spp_witness_check.md)),
    each used only when
    [`uc_certificate_allowed()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certificate_allowed.md)
    permits it for the mode. Skipped when `exact = TRUE`.

2.  **Heuristic witness search**: Nelder-Mead over the interventional
    marginals in the Evans box, with \\((s, t)\\) eliminated by
    [`uc_exact_st_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_exact_st_check.md),
    followed by alternating LPs. A candidate is accepted only if its
    residual, recomputed from an explicit transport plan (or from the
    cuts, for relaxations), is at most `tol_member`.

3.  **Branch-and-bound** with
    [`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md)
    (if `certify = TRUE`). If it ends with `"unknown"` and
    `escalate = TRUE`, it is run once more in exact arithmetic with
    `tol_prune = 1e-11` and budget `escalate_nodes`, `escalate_time`.
    This settles distributions whose distance to the model lies between
    `tol_member` and `tol_prune`.

A failed heuristic search is never reported as non-membership: with
`certify = FALSE` it gives `"unknown"`.

**What the statuses mean.** `"member"` means an explicit realization was
found whose distribution is within L1 distance `tol_member` (default
`1e-10`) of `p`, checked in floating point (even when `exact = TRUE`).
`"non_member"` means the branch-and-bound discarded every box (or a
closed-form certificate failed); `distance_lb` then bounds the L1
distance from `p` to the model from below for a rational
branch-and-bound proof. The fast inequalities verify proposed violations
in rational arithmetic; for a double `p` they refer to the law with
exactly its binary64 values. The `"bnb"` certificate relies on
floating-point LP decisions.

**Relaxations.** The relaxation modes decide feasibility of a subset of
the 204 cuts in
[`uc_build_cuts()`](https://sachsmc.github.io/uc-dag/r/reference/uc_build_cuts.md)
instead of the full model, and report `"passes"` / `"fails"` rather than
membership. Since the cut subset is implied by the model, `"fails"`
implies non-membership, but `"passes"` does not imply membership.

The heuristic search calls
[`set.seed()`](https://rdrr.io/r/base/Random.html) with `seed`, which
changes the global random number stream.

## References

Evans, R. J. (2012). Graphical methods for inequality constraints in
marginalized DAGs. *IEEE International Workshop on Machine Learning for
Signal Processing*.
[doi:10.48550/arXiv.1209.2978](https://doi.org/10.48550/arXiv.1209.2978)

Sihag, S., Patra, P., and Pan, A. K. (2026). Full characterization of
classicality in minimal no-input causal network: A noise-robust witness.
[doi:10.48550/arXiv.2612.00261](https://doi.org/10.48550/arXiv.2612.00261)

## See also

[`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md)
for the solver,
[`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bounds.md)
and
[`vignette("ate-bounds", package = "ucbinary")`](https://sachsmc.github.io/uc-dag/r/articles/ate-bounds.md)
for causal effects,
[`vignette("getting-started", package = "ucbinary")`](https://sachsmc.github.io/uc-dag/r/articles/getting-started.md)

## Examples

``` r
# In the model: an explicit witness
p4545 <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
r <- uc_membership_check(p4545)
r$status
#> [1] "member"
r$certificate
#> [1] "witness"
r$alpha; r$beta
#> [1] 0.5 0.0 0.0 0.5
#> [1] 0.0 0.9 0.1 0.0

# Passes Evans 4.2 but is not in the model (refuted in closed form)
p4050 <- uc_dist(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
uc_membership_check(p4050)[c("status", "certificate", "stage")]
#> $status
#> [1] "non_member"
#> 
#> $certificate
#> [1] "cross_ratio"
#> 
#> $stage
#> [1] "antidiag_cross_ratio:fx=0,fy0=0,fy1=0,fz0=0,fz1=0,sw=0"
#> 

# A relaxation: only orbit 1 (Evans 4.2)
uc_membership_check(p4050, mode = "evans_only")$status
#> [1] "passes"
```
