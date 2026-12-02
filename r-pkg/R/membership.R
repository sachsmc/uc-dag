# UC membership and relaxation checks: the user-facing decision procedure.

# Validate cut_rows: non-empty finite integer indices in 1..n_cuts, no NA.
.uc_validate_cut_rows <- function(cut_rows, n_cuts = nrow(uc_build_cuts()$P)) {
  if (is.null(cut_rows) || length(cut_rows) == 0L) {
    stop(sprintf("cut_rows must be a non-empty integer vector of indices in 1..%d.", n_cuts))
  }
  if (anyNA(cut_rows)) {
    stop("cut_rows must not contain NA or NaN values.")
  }
  if (!is.numeric(cut_rows)) {
    stop(sprintf("cut_rows must contain integer indices in 1..%d.", n_cuts))
  }
  if (any(!is.finite(cut_rows))) {
    stop("cut_rows must contain only finite values.")
  }
  if (any(cut_rows != floor(cut_rows))) {
    stop("cut_rows must contain integer indices (no fractional values).")
  }
  if (any(cut_rows < 1 | cut_rows > n_cuts)) {
    stop(sprintf("cut_rows indices must lie in 1..%d.", n_cuts))
  }
  sort(unique(as.integer(cut_rows)))
}

# Resolve a membership mode to (kind, cut rows).
.uc_mode_rows <- function(mode, cut_rows = NULL) {
  cuts <- uc_build_cuts()
  switch(mode,
         full = list(kind = "full", rows = seq_len(nrow(cuts$P))),
         relaxation_126 = list(kind = "relaxation", rows = cuts$rows_relaxation_126),
         decoupled_104 = list(kind = "relaxation", rows = cuts$rows_decoupled_104),
         evans_only = list(kind = "relaxation", rows = cuts$rows_evans),
         custom = {
           if (is.null(cut_rows)) stop("mode = \"custom\" needs cut_rows")
           list(kind = "relaxation", rows = .uc_validate_cut_rows(cut_rows, nrow(cuts$P)))
         })
}

#' Certified UC membership check
#'
#' Decides whether a distribution of three binary variables is compatible with
#' the unrelated confounding graph (or with a relaxation of it), with a
#' certificate for the answer. This is the recommended entry point.
#'
#' The check runs in three stages and stops at the first that settles the
#' question:
#' 1. **Closed-form certificates** ([uc_evans_bounds()],
#'    [uc_k159_poly_check()], [uc_antidiag_cross_ratio_check()],
#'    [uc_spp_witness_check()]), each used only when [uc_certificate_allowed()]
#'    permits it for the mode. Skipped when `exact = TRUE`.
#' 2. **Heuristic witness search**: Nelder-Mead over the interventional
#'    marginals in the Evans box, with \eqn{(s, t)} eliminated by
#'    [uc_exact_st_check()], followed by alternating LPs. A candidate is
#'    accepted only if its residual, recomputed from an explicit transport plan
#'    (or from the cuts, for relaxations), is at most `tol_member`.
#' 3. **Branch-and-bound** with [uc_certify()] (if `certify = TRUE`). If it
#'    ends with `"unknown"` and `escalate = TRUE`, it is run once more in exact
#'    arithmetic with `tol_prune = 1e-11` and budget `escalate_nodes`,
#'    `escalate_time`. This settles distributions whose distance to the model
#'    lies between `tol_member` and `tol_prune`.
#'
#' A failed heuristic search is never reported as non-membership: with
#' `certify = FALSE` it gives `"unknown"`.
#'
#' **What the statuses mean.** `"member"` means an explicit realization was
#' found whose distribution is within L1 distance `tol_member` (default
#' `1e-10`) of `p`, checked in floating point (even when `exact = TRUE`).
#' `"non_member"` means the branch-and-bound discarded every box (or a
#' closed-form certificate failed); `distance_lb` then bounds the L1 distance
#' from `p` to the model from below. The certificate field says how reliable
#' this is: `"bnb_exact"` is a proof of non-membership in exact rational
#' arithmetic; `"bnb"`, `"evans"`, `"k159"`, `"cross_ratio"` and `"spp_w"` are
#' floating-point computations (reliable up to LP and rounding error).
#'
#' **Relaxations.** The relaxation modes decide feasibility of a subset of the
#' 204 cuts in [uc_build_cuts()] instead of the full model, and report
#' `"passes"` / `"fails"` rather than membership. Since the cut subset is
#' implied by the model, `"fails"` implies non-membership, but `"passes"` does
#' not imply membership.
#'
#' The heuristic search calls [set.seed()] with `seed`, which changes the
#' global random number stream.
#'
#' @inheritParams uc_certify
#' @param mode `"full"` (UC membership), or a relaxation: `"relaxation_126"`
#'   (the nine decoupled orbits plus orbits 24, 17, 14 and 21; 126 cuts),
#'   `"decoupled_104"` (the nine decoupled orbits; 104 cuts), `"evans_only"`
#'   (orbit 1, which is Evans's Theorem 4.2; decided in closed form), or
#'   `"custom"` (the cuts in `cut_rows`).
#' @param n_restarts Number of Nelder-Mead restarts in the heuristic witness
#'   search.
#' @param seed Random seed for the restarts.
#' @param cut_rows Rows of [uc_build_cuts()] for `mode = "custom"`.
#' @param pure If `TRUE`, use only the cuts themselves: Evans 4.2 (which is
#'   orbit 1) is still applied when allowed, but not `uc_k159_poly`, the
#'   cross-ratio law, or the Sihag--Patra--Pan witness ([uc_spp_witness_check()]).
#' @param certify If `TRUE`, run [uc_certify()] when the heuristic finds no
#'   witness; if `FALSE`, report `"unknown"` instead.
#' @param exact If `TRUE`, skip the floating-point closed-form certificates and
#'   verify every branch-and-bound pruning bound in [uc_certify()] in exact
#'   rational arithmetic (for boxes whose floating-point LP bound exceeds
#'   `tol_prune`), making refutation (`"non_member"` / `"fails"` /
#'   `"infeasible"`) a rigorous proof for the exact rational `p` (a
#'   [gmp::bigq] `p` is used as given). Positive verdicts (`"member"` /
#'   `"passes"` / `"feasible"`) are still witnessed in floating point to within
#'   L1 tolerance `tol_member` (default `1e-10`), so a non-UC distribution
#'   within `tol_member` of the model can still return a positive verdict under
#'   `exact = TRUE`.
#' @param max_nodes,time_limit Budget for [uc_certify()].
#' @param tol_prune Pruning threshold of [uc_certify()] in floating-point mode.
#' @param escalate If `TRUE`, retry an `"unknown"` result once in exact mode
#'   with `tol_prune = 1e-11`.
#' @param escalate_nodes,escalate_time Budget (nodes, seconds) of the
#'   escalated run.
#' @return A list with
#'   * `status`: `"member"`, `"non_member"` or `"unknown"` in full mode;
#'     `"passes"`, `"fails"` or `"unknown"` for relaxations;
#'   * `in_uc` (full mode only): `TRUE`, `FALSE` or `NA`;
#'   * `certificate`: `"witness"`, `"bnb"`, `"bnb_exact"`, `"evans"`,
#'     `"k159"`, `"cross_ratio"`, `"spp_w"`, or `NA` when unknown;
#'   * `stage`: a label of the deciding stage, such as `"witness:full"`,
#'     `"bnb_exact:full"`, `"evans_4.2"`, `"uc_k159_poly:<symmetry>"`,
#'     `"antidiag_cross_ratio:<symmetry>"`, `"spp_witness:<symmetry>"`, or
#'     `"heuristic_only:full"`;
#'   * `margin`: the best merit of the heuristic search (non-negative when it
#'     found a point satisfying the cuts);
#'   * `alpha`, `beta`: the witness, if any;
#'   * `verification`: [uc_verify_witness()] applied to the witness, if any;
#'   * `distance_lb`: lower bound on the residual for a branch-and-bound
#'     non-member (see [uc_certify()]), otherwise `NA`;
#'   * `budget`: the budget record of [uc_certify()], or `NULL` if it was not
#'     run;
#'   * `mode`: the mode.
#' @references
#' Evans, R. J. (2012). Graphical methods for inequality constraints in
#' marginalized DAGs. *IEEE International Workshop on Machine Learning for
#' Signal Processing*. \doi{10.48550/arXiv.1209.2978}
#'
#' Sihag, S., Patra, P., and Pan, A. K. (2026). Full characterization of
#' classicality in minimal no-input causal network: A noise-robust witness.
#' \doi{10.48550/arXiv.2612.00261}
#' @seealso [uc_certify()] for the solver, [uc_ate_bounds()] for causal
#'   effects, `vignette("getting-started", package = "ucbinary")`
#' @examples
#' # In the model: an explicit witness
#' p4545 <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
#' r <- uc_membership_check(p4545)
#' r$status
#' r$certificate
#' r$alpha; r$beta
#'
#' # Passes Evans 4.2 but is not in the model (refuted in closed form)
#' p4050 <- uc_dist(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
#' uc_membership_check(p4050)[c("status", "certificate", "stage")]
#'
#' # A relaxation: only orbit 1 (Evans 4.2)
#' uc_membership_check(p4050, mode = "evans_only")$status
#' @export
uc_membership_check <- function(p,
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
                                tol_prune = 1e-7,
                                escalate = TRUE,
                                escalate_nodes = 5000L,
                                escalate_time = 300) {
  mode <- match.arg(mode)
  p_in <- p
  p <- .uc_validate_p(p)
  p_cert <- if (exact && inherits(p_in, "bigq")) p_in else p
  mr <- .uc_mode_rows(mode, cut_rows)
  kind <- mr$kind; rows <- mr$rows
  ok_lab <- if (kind == "full") "member" else "passes"
  no_lab <- if (kind == "full") "non_member" else "fails"
  finish <- function(status, certificate, stage, margin = NA_real_, alpha = NULL, beta = NULL,
                     distance_lb = NA_real_, budget = NULL) {
    verif <- if (!is.null(alpha)) uc_verify_witness(p, alpha, beta, rows) else NULL
    res <- list(status = status, certificate = certificate, stage = stage, margin = margin,
                alpha = alpha, beta = beta, verification = verif, distance_lb = distance_lb,
                budget = budget, mode = mode)
    if (kind == "full") res$in_uc <- switch(status, member = TRUE, non_member = FALSE, NA)
    res
  }
  if (!exact) {
    fc <- .uc_fast_certificates(p, kind, rows, pure)
    if (!is.null(fc)) return(finish(no_lab, fc$certificate, fc$stage))
    if (mode == "evans_only") return(finish(ok_lab, "evans", "evans_4.2"))
  }
  prob <- .uc_bnb_problem(p, kind, if (kind == "full") NULL else rows)
  hs <- .uc_search_witness(p, rows, prob, n_restarts = n_restarts, seed = seed, tol_member = tol_member)
  if (isTRUE(hs$found)) {
    return(finish(ok_lab, "witness", paste0("witness:", mode), margin = hs$merit,
                  alpha = hs$cand$alpha, beta = hs$cand$beta))
  }
  if (!certify) return(finish("unknown", NA_character_, paste0("heuristic_only:", mode), margin = hs$merit))
  cr <- uc_certify(p_cert, mode = kind, cut_rows = if (kind == "full") NULL else rows,
                   max_nodes = max_nodes, time_limit = time_limit, tol_member = tol_member,
                   tol_prune = tol_prune, exact = exact, certificates = FALSE)
  if (cr$status == "unknown" && escalate && (!exact || tol_prune > 1e-11)) {
    cr2 <- uc_certify(if (inherits(p_in, "bigq")) p_in else p, mode = kind,
                      cut_rows = if (kind == "full") NULL else rows,
                      max_nodes = escalate_nodes, time_limit = escalate_time, tol_member = tol_member,
                      tol_prune = 1e-11, exact = TRUE, certificates = FALSE)
    if (cr2$status != "unknown") cr <- cr2
  }
  w <- cr$witness
  finish(cr$status, cr$certificate,
         paste0(if (is.na(cr$certificate)) "unknown" else cr$certificate, ":", mode),
         margin = hs$merit, alpha = w$alpha, beta = w$beta,
         distance_lb = cr$distance_lb, budget = cr$budget)
}
