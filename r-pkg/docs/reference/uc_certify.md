# Certified membership by spatial branch-and-bound

Decides whether `p` is in the UC model (full mode) or satisfies a subset
of the cuts (relaxation mode), by branch-and-bound over the
response-type distributions \\((\alpha, \beta)\\). Returns either a
verified witness or a lower bound on the distance from `p` to the model.

## Usage

``` r
uc_certify(
  p,
  mode = c("full", "relaxation"),
  cut_rows = NULL,
  ate_range = NULL,
  max_nodes = 20000L,
  time_limit = Inf,
  tol_prune = 1e-07,
  tol_member = 1e-10,
  exact = FALSE,
  certificates = TRUE,
  warm_start = NULL,
  verbose = FALSE,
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

  `"full"` (the UC model, with exact transport constraints) or
  `"relaxation"` (only the cuts in `cut_rows`).

- cut_rows:

  Rows of
  [`uc_build_cuts()`](https://sachsmc.github.io/uc-dag/r/reference/uc_build_cuts.md)
  for relaxation mode; ignored in full mode.

- ate_range:

  Optional `c(lo, hi)`: consider only realizations whose ATE \\(P(Y(1)
  = 1) - P(Y(0) = 1)\\) lies in \\(\[lo, hi\]\\).

- max_nodes:

  Maximum number of boxes to expand before giving up with status
  `"unknown"`.

- time_limit:

  Elapsed-time budget in seconds, checked between solver calls. An
  individual solver call can finish after the deadline.

- tol_prune:

  A box is discarded only when its LP bound exceeds this threshold (in
  exact mode, additionally only when a rational bound is positive).

- tol_member:

  A candidate is accepted as a witness when its a posteriori residual is
  at most this.

- exact:

  If `TRUE`, discard boxes only on bounds verified in exact rational
  arithmetic, making `"non_member"` rigorous. Slower. A double `p` is
  read as the rational law with exactly its binary64 values, so pass a
  gmp::bigq vector to give a decimal or rational law exactly. The first
  such call in a session warns (condition class
  `ucbinary_exact_double`);
  `options(ucbinary.warn_exact_double = FALSE)` silences the warning.

- certificates:

  If `TRUE`, try the closed-form certificates first. Exact mode uses the
  rational branch-and-bound path.

- warm_start:

  Optional list of candidates `list(alpha = , beta = )` to check before
  the search.

- verbose:

  If `TRUE`, report progress every 500 nodes.

- return_proof:

  With `exact = TRUE`, return the rational refutation and its partition
  for
  [`uc_check_proof()`](https://sachsmc.github.io/uc-dag/r/reference/uc_check_proof.md).

- require_exact_witness:

  With `exact = TRUE`, accept a positive result only after recovering a
  rational witness for the exact target. Approximate candidates can
  guide the search.

## Value

A list with

- `status`: `"member"`, `"non_member"` or `"unknown"` in full mode;
  `"passes"`, `"fails"` or `"unknown"` in relaxation mode;

- `certificate`: how the status was obtained: `"witness"`,
  `"rational_witness"`, `"bnb"` (floating-point branch-and-bound),
  `"bnb_exact"` (exact), `"evans"`, `"k159"`, `"cross_ratio"`, `"spp_w"`
  (closed-form checks), or `NA` when unknown;

- `mode`, `exact`: the arguments;

- `evidence`: the guarantee of the verdict;

- `exact_target`: the rational law used in an exact computation, or
  `NULL`;

- `proof`: optional replay data for a rational branch-and-bound
  refutation. Check it with
  [`uc_check_proof()`](https://sachsmc.github.io/uc-dag/r/reference/uc_check_proof.md).

- `distance_lb`: for a branch-and-bound non-member, the lower bound on
  the residual described above; otherwise `NA`;

- `witness`: for a member, a list with `alpha`, `beta`, `residual` and
  `ate`; otherwise `NULL`;

- `budget`: a list with `nodes` (boxes expanded), `lps` (LPs solved),
  `seconds`, `open_nodes` and `min_open_bound` (when stopped early),
  `exact_fallbacks` (exact rational re-solves) and `lp_failures`.

## Details

Each node of the search is a box \\(\[\alpha_L, \alpha_U\] \times
\[\beta_L, \beta_U\]\\). On a box, the product \\(M = \alpha
\beta^\top\\) is replaced by its McCormick envelope and a linear program
minimizes the residual: in full mode the L1 distance between `p` and the
distribution of a transport plan for \\(M\\), in relaxation mode the
total violation of the cuts in `cut_rows`. If the minimum exceeds the
pruning threshold, the box contains no realization and is discarded;
otherwise the LP solution is checked as a candidate and the box is split
along the coordinate with the largest McCormick gap. The search visits
boxes in order of their bound.

**What is certified.**

- `status = "member"` (or `"passes"`): an explicit \\((\alpha, \beta)\\)
  (and transport plan) whose residual, recomputed a posteriori in
  floating point, is at most `tol_member`. In full mode this means `p`
  is within L1 distance `tol_member` of a UC distribution. Inaccuracy of
  the LP can only make acceptance stricter. Set
  `require_exact_witness = TRUE` with exact mode to require rational
  attainment.

- `status = "non_member"` (or `"fails"`): every box was discarded.
  `distance_lb` is the smallest bound over the discarded boxes, a lower
  bound on the L1 distance from `p` to the model (full mode) or on the
  total cut violation (relaxation). With `exact = FALSE` the bounds are
  floating-point LP optima, used only when they exceed `tol_prune`
  (default `1e-7`), so the result is reliable up to the LP solver's
  accuracy. With `exact = TRUE` a box is discarded only when a bound
  evaluated in rational arithmetic is positive: a Lagrangian bound from
  the LP duals (Neumaier and Shcherbina 2004), or, if that bound is not
  positive, an exact rational solve of the node LP with
  [`rcdd::lpcdd()`](https://rdrr.io/pkg/rcdd/man/lpcdd.html). The result
  is then a proof. A double-precision `p` is first renormalized exactly,
  so the proof is for that rational distribution; pass a
  [`gmp::as.bigq()`](https://rdrr.io/pkg/gmp/man/bigrational.html)
  vector to certify a given rational `p`.

- `status = "unknown"`: the budget (`max_nodes`, `time_limit`) ran out.
  This typically happens when the distance from `p` to the model lies
  between `tol_member` and `tol_prune`;
  [`uc_membership_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)
  then retries in exact mode with a smaller threshold.

With `certificates = TRUE` (and `exact = FALSE`), the closed-form checks
[`uc_evans_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_evans_bounds.md),
[`uc_k159_poly_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_k159_poly_check.md),
[`uc_antidiag_cross_ratio_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_antidiag_cross_ratio_check.md)
and
[`uc_spp_witness_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_spp_witness_check.md)
are tried first, when
[`uc_certificate_allowed()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certificate_allowed.md)
permits them for the mode. They verify proposed refutations against the
rational target.

With `ate_range`, only realizations whose ATE \\(\beta_3 - \beta_2\\)
lies in \\(\[lo, hi\]\\) count: the ATE constraint is relaxed with slack
variables that are added to the residual, and a witness must satisfy it
within `tol_member`. A `"non_member"` result then certifies that no
realization has its ATE in the range.

## References

Evans, R. J. (2012). Graphical methods for inequality constraints in
marginalized DAGs. *IEEE International Workshop on Machine Learning for
Signal Processing*.
[doi:10.48550/arXiv.1209.2978](https://doi.org/10.48550/arXiv.1209.2978)

McCormick, G. P. (1976). Computability of global solutions to factorable
nonconvex programs: Part I. Convex underestimating problems.
*Mathematical Programming*, 10, 147–175.

Neumaier, A. and Shcherbina, O. (2004). Safe bounds in linear and
mixed-integer linear programming. *Mathematical Programming*, 99,
283–296.

Sihag, S., Patra, P., and Pan, A. K. (2026). Full characterization of
classicality in minimal no-input causal network: A noise-robust witness.
[doi:10.48550/arXiv.2612.00261](https://doi.org/10.48550/arXiv.2612.00261)

## See also

[`uc_membership_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)
(recommended entry point, adds a fast heuristic witness search and
escalation),
[`uc_ate_gap_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_gap_certify.md)

## Examples

``` r
# Midpoint of two UC distributions: not in the model (non-convexity),
# refuted by branch-and-bound alone
p_mid <- 0.5 * uc_dist(0, 0, 1/4, 1/4, 1/4, 1/4, 0, 0) +
  0.5 * uc_dist(0, 0, 9/16, 3/16, 1/16, 3/16, 0, 0)
r <- uc_certify(p_mid, certificates = FALSE)
r$status
#> [1] "non_member"
r$distance_lb
#> [1] 0.0125

# An exact rational certificate
q <- gmp::as.bigq(c("0", "0", "2/5", "1/20", "1/20", "1/2", "0", "0"))
uc_certify(q, exact = TRUE)[c("status", "certificate", "distance_lb")]
#> $status
#> [1] "non_member"
#> 
#> $certificate
#> [1] "bnb_exact"
#> 
#> $distance_lb
#> [1] 0.0015625
#> 
```
