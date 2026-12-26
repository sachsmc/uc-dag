# ucbinary: certified membership and causal bounds for the binary UC model

The unrelated confounding (UC) DAG of Evans (2012, Figure 3) has
observed binary variables \\(X, Y, Z)\\ and two independent latent
variables: \$\$U_1 \to X,\\ U_1 \to Z,\\ U_2 \to X,\\ U_2 \to Y,\\ X \to
Z,\\ X \to Y,\qquad U_1 \perp U_2.\$\$ The package decides whether a
distribution \\p\\ of \\(X, Y, Z)\\ is induced by some structural causal
model with this graph, and bounds the average treatment effect \\P(Y(1)
= 1) - P(Y(0) = 1)\\ over all such models.

## The reduction

A UC model for \\p\\ exists if and only if there are distributions
\\\alpha\\ over the four response functions of \\Z\\ (as a function of
\\X\\) and \\\beta\\ over the four response functions of \\Y\\ such that
the product table \\M = \alpha \beta^\top\\ can be transported onto
\\p\\: each pair of response types is assigned to \\X = 0\\ or \\X =
1\\, and the assignment reproduces \\p\\. By Hall's theorem
(max-flow/min-cut), this transport exists if and only if \\(\alpha,
\beta)\\ satisfies 256 bilinear cut inequalities. Both equivalences (to
response-type products and to all 256 cuts) are proved in Lean 4 in the
`lean/` directory of the source repository; the further reduction from
256 cuts to 204 facets is computed in R via exact rational facet
enumeration (rcdd, see
[`uc_build_cuts()`](https://sachsmc.github.io/uc-dag/r/reference/uc_build_cuts.md)).

The remaining question, whether some \\(\alpha, \beta)\\ satisfies the
cuts, is non-convex.
[`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md)
answers it by spatial branch-and-bound with McCormick relaxations of
\\\alpha \beta^\top\\: it returns either a verified witness or a lower
bound on the L1 distance from \\p\\ to the model. With `exact = TRUE`
every pruning step (above `tol_prune`) is verified in exact rational
arithmetic (gmp, rcdd), certifying non-membership rigorously, while
membership is witnessed in floating point to within `tol_member`.

## Main functions

- Distributions:
  [`uc_dist()`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist.md),
  [`uc_dist_from_array()`](https://sachsmc.github.io/uc-dag/r/reference/uc_dist_from_array.md),
  [`uc_idx()`](https://sachsmc.github.io/uc-dag/r/reference/uc_idx.md),
  [`uc_sample_true()`](https://sachsmc.github.io/uc-dag/r/reference/uc_sample_true.md).

- Membership:
  [`uc_membership_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_membership_check.md)
  (recommended entry point) and the underlying solver
  [`uc_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_certify.md).

- Closed-form necessary conditions:
  [`uc_evans_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_evans_bounds.md),
  [`uc_k159_poly_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_k159_poly_check.md),
  [`uc_antidiag_cross_ratio_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_antidiag_cross_ratio_check.md),
  [`uc_spp_witness_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_spp_witness_check.md).

- Cut structure:
  [`uc_build_cuts()`](https://sachsmc.github.io/uc-dag/r/reference/uc_build_cuts.md),
  [`uc_symmetries()`](https://sachsmc.github.io/uc-dag/r/reference/uc_symmetries.md),
  [`uc_symmetries_full()`](https://sachsmc.github.io/uc-dag/r/reference/uc_symmetries_full.md),
  [`uc_exact_st_check()`](https://sachsmc.github.io/uc-dag/r/reference/uc_exact_st_check.md),
  [`uc_verify_witness()`](https://sachsmc.github.io/uc-dag/r/reference/uc_verify_witness.md).

- Average treatment effect:
  [`uc_ate_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bounds.md),
  [`uc_ate_bracket()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_bracket.md),
  [`uc_ate_feasible()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_feasible.md),
  [`uc_ate_gap_certify()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_gap_certify.md),
  [`uc_evans_ate_bounds()`](https://sachsmc.github.io/uc-dag/r/reference/uc_evans_ate_bounds.md).

- Sampling error:
  [`uc_ate_confint()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_confint.md)
  (confidence set for the average treatment effect, from counts,
  optionally with proofs in rational arithmetic) and
  [`uc_confidence_region()`](https://sachsmc.github.io/uc-dag/r/reference/uc_confidence_region.md)
  (confidence region for \\p\\).

See
[`vignette("getting-started", package = "ucbinary")`](https://sachsmc.github.io/uc-dag/r/articles/getting-started.md)
for a tutorial,
[`vignette("ate-bounds", package = "ucbinary")`](https://sachsmc.github.io/uc-dag/r/articles/ate-bounds.md)
for bounds on the average treatment effect,
[`vignette("confidence-bounds", package = "ucbinary")`](https://sachsmc.github.io/uc-dag/r/articles/confidence-bounds.md)
for confidence sets from the counts of a sample, and
[`vignette("characterization", package = "ucbinary")`](https://sachsmc.github.io/uc-dag/r/articles/characterization.md)
for the mathematical background and the certified benchmark results.

## Conventions

A distribution is a length-8 vector in the order
`p000, p100, p010, p110, p001, p101, p011, p111`, where `pxyz` is \\P(X
= x, Y = y, Z = z)\\ and the index of `pxyz` is `uc_idx(x, y, z)` \\=
1 + x + 2y + 4z\\.

A response function \\r: \\0, 1\\ \to \\0, 1\\\\ is stored at index
\\1 + r(0) + 2 r(1)\\: 1 = constant 0, 2 = \\r(x) = 1 - x\\, 3 = \\r(x)
= x\\, 4 = constant 1. `alpha` is the distribution of the response
function of \\Z\\, `beta` that of \\Y\\, and the ATE is
`beta[3] - beta[2]`
([`uc_ate_from_beta()`](https://sachsmc.github.io/uc-dag/r/reference/uc_ate_from_beta.md)).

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

Useful links:

- <https://sachsmc.github.io/uc-dag/r/>

- <https://github.com/sachsmc/uc-dag>

- Report bugs at <https://github.com/sachsmc/uc-dag/issues>

## Author

**Maintainer**: Michael C. Sachs <sachsmc@gmail.com>
