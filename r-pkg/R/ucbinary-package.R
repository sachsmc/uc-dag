#' ucbinary: certified membership and causal bounds for the binary UC model
#'
#' The unrelated confounding (UC) DAG of Evans (2012, Figure 3) has observed
#' binary variables \eqn{(X, Y, Z)} and two independent latent variables:
#' \deqn{U_1 \to X,\ U_1 \to Z,\ U_2 \to X,\ U_2 \to Y,\ X \to Z,\ X \to Y,\qquad U_1 \perp U_2.}
#' The package decides whether a distribution \eqn{p} of \eqn{(X, Y, Z)} is
#' induced by some structural causal model with this graph, and bounds the
#' average treatment effect \eqn{P(Y(1) = 1) - P(Y(0) = 1)} over all such models.
#'
#' @section The reduction:
#' A UC model for \eqn{p} exists if and only if there are distributions
#' \eqn{\alpha} over the four response functions of \eqn{Z} (as a function of
#' \eqn{X}) and \eqn{\beta} over the four response functions of \eqn{Y} such
#' that the product table \eqn{M = \alpha \beta^\top} can be transported onto
#' \eqn{p}: each pair of response types is assigned to \eqn{X = 0} or \eqn{X = 1},
#' and the assignment reproduces \eqn{p}. By Hall's theorem (max-flow/min-cut),
#' this transport exists if and only if \eqn{(\alpha, \beta)} satisfies 256
#' bilinear cut inequalities. Both equivalences (to response-type products and
#' to all 256 cuts) are proved in Lean 4 in the `lean/` directory of the source
#' repository; the further reduction from 256 cuts to 204 facets is computed in
#' R via exact rational facet enumeration (\pkg{rcdd}, see [uc_build_cuts()]).
#'
#' The remaining question, whether some \eqn{(\alpha, \beta)} satisfies the
#' cuts, is non-convex. [uc_certify()] answers it by spatial branch-and-bound
#' with McCormick relaxations of \eqn{\alpha \beta^\top}: it returns either a
#' verified witness or a lower bound on the L1 distance from \eqn{p} to the
#' model. With `exact = TRUE` every pruning step (above `tol_prune`) is verified
#' in exact rational arithmetic (\pkg{gmp}, \pkg{rcdd}), certifying
#' non-membership rigorously, while membership is witnessed in floating point to
#' within `tol_member`.
#'
#' @section Main functions:
#' * Distributions: [uc_dist()], [uc_dist_from_array()], [uc_idx()],
#'   [uc_sample_true()].
#' * Membership: [uc_membership_check()] (recommended entry point) and the
#'   underlying solver [uc_certify()].
#' * Closed-form necessary conditions: [uc_evans_bounds()],
#'   [uc_k159_poly_check()], [uc_antidiag_cross_ratio_check()],
#'   [uc_spp_witness_check()].
#' * Cut structure: [uc_build_cuts()], [uc_symmetries()],
#'   [uc_symmetries_full()], [uc_exact_st_check()], [uc_verify_witness()].
#' * Average treatment effect: [uc_ate_bounds()], [uc_ate_bracket()],
#'   [uc_ate_feasible()], [uc_ate_gap_certify()], [uc_evans_ate_bounds()].
#' * Sampling error: [uc_ate_confint()] (confidence set for the average treatment
#'   effect, from counts, optionally with proofs in rational arithmetic) and
#'   [uc_confidence_region()] (confidence region for \eqn{p}).
#'
#' See `vignette("getting-started", package = "ucbinary")` for a tutorial,
#' `vignette("ate-bounds", package = "ucbinary")` for bounds on the average
#' treatment effect, `vignette("confidence-bounds", package = "ucbinary")` for
#' confidence sets from the counts of a sample, and
#' `vignette("characterization", package = "ucbinary")` for the mathematical
#' background and the certified benchmark results.
#'
#' @section Conventions:
#' A distribution is a length-8 vector in the order
#' `p000, p100, p010, p110, p001, p101, p011, p111`, where `pxyz` is
#' \eqn{P(X = x, Y = y, Z = z)} and the index of `pxyz` is `uc_idx(x, y, z)`
#' \eqn{= 1 + x + 2y + 4z}.
#'
#' A response function \eqn{r: \{0, 1\} \to \{0, 1\}} is stored at index
#' \eqn{1 + r(0) + 2 r(1)}: 1 = constant 0, 2 = \eqn{r(x) = 1 - x}, 3 =
#' \eqn{r(x) = x}, 4 = constant 1. `alpha` is the distribution of the response
#' function of \eqn{Z}, `beta` that of \eqn{Y}, and the ATE is
#' `beta[3] - beta[2]` ([uc_ate_from_beta()]).
#'
#' @references
#' Evans, R. J. (2012). Graphical methods for inequality constraints in
#' marginalized DAGs. *IEEE International Workshop on Machine Learning for
#' Signal Processing*. \doi{10.48550/arXiv.1209.2978}
#'
#' McCormick, G. P. (1976). Computability of global solutions to factorable
#' nonconvex programs: Part I. Convex underestimating problems.
#' *Mathematical Programming*, 10, 147--175.
#'
#' Neumaier, A. and Shcherbina, O. (2004). Safe bounds in linear and
#' mixed-integer linear programming. *Mathematical Programming*, 99, 283--296.
#'
#' Sihag, S., Patra, P., and Pan, A. K. (2026). Full characterization of
#' classicality in minimal no-input causal network: A noise-robust witness.
#' \doi{10.48550/arXiv.2612.00261}
#'
#' @keywords internal
#' @importFrom stats na.omit optim rexp rgamma rnorm runif
"_PACKAGE"

# Package-level cache for the symmetry group and the cut table (filled on first use).
.uc_env <- new.env(parent = emptyenv())
