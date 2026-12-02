# The average treatment effect ATE = P(Y(1) = 1) - P(Y(0) = 1): bounds, brackets and gaps.

#' ATE of a response-type distribution
#'
#' The average treatment effect of \eqn{X} on \eqn{Y},
#' \eqn{P(Y(1) = 1) - P(Y(0) = 1)}, as a function of the distribution
#' \eqn{\beta} of the response function of \eqn{Y}.
#'
#' With \eqn{\beta} indexed by \eqn{1 + r(0) + 2 r(1)},
#' \eqn{P(Y(1) = 1) = \beta_3 + \beta_4} and \eqn{P(Y(0) = 1) = \beta_2 +
#' \beta_4}, so the ATE is \eqn{\beta_3 - \beta_2}: the probability that
#' treatment helps minus the probability that it hurts.
#'
#' @param beta Length-4 distribution of the response function of \eqn{Y}.
#' @return The ATE, a number in \eqn{[-1, 1]}.
#' @seealso [uc_ate_bounds()]
#' @examples
#' uc_ate_from_beta(c(0.1, 0.2, 0.6, 0.1))
#' @export
uc_ate_from_beta <- function(beta) {
  beta <- as.numeric(beta)
  beta[3] - beta[2]
}

#' Evans (2012) bounds on the ATE
#'
#' Closed-form outer bounds on the ATE implied by Evans's Theorem 4.2: the
#' interval \eqn{[b_0^{lo} - b_1^{hi},\ b_0^{hi} - b_1^{lo}]}, where
#' \eqn{[b_\xi^{lo}, b_\xi^{hi}]} is the range of \eqn{P(Y(\xi) = 0)} from
#' [uc_evans_bounds()].
#'
#' These bounds are valid for the UC model but generally not sharp: the UC
#' identified set can be strictly smaller and need not be an interval (see
#' [uc_ate_bounds()]).
#'
#' @inheritParams uc_evans_bounds
#' @return A list with `ok` (whether Evans 4.2 holds), `ate_lo`, `ate_hi`,
#'   and `b0_range`, `b1_range` (the ranges of \eqn{P(Y(0) = 0)} and
#'   \eqn{P(Y(1) = 0)}); the bounds are `NA` when `ok` is `FALSE`.
#' @references
#' Evans, R. J. (2012). Graphical methods for inequality constraints in
#' marginalized DAGs. *IEEE International Workshop on Machine Learning for
#' Signal Processing*. \doi{10.48550/arXiv.1209.2978}
#' @seealso [uc_ate_bounds()] for the sharp UC bounds
#' @examples
#' uc_evans_ate_bounds(uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0))
#' @export
uc_evans_ate_bounds <- function(p, tol = 1e-12) {
  ev <- uc_evans_bounds(p, tol = tol)
  if (!ev$ok) {
    return(list(ok = FALSE, ate_lo = NA_real_, ate_hi = NA_real_,
                b0_range = c(NA_real_, NA_real_), b1_range = c(NA_real_, NA_real_)))
  }
  list(
    ok = TRUE,
    ate_lo = ev$x0$b_lo - ev$x1$b_hi,
    ate_hi = ev$x0$b_hi - ev$x1$b_lo,
    b0_range = c(ev$x0$b_lo, ev$x0$b_hi),
    b1_range = c(ev$x1$b_lo, ev$x1$b_hi)
  )
}

#' Is a given ATE value compatible with the model?
#'
#' Decides whether some UC realization of `p` (or of a relaxation) has ATE
#' exactly `delta`.
#'
#' The stages parallel [uc_membership_check()]: closed-form certificates
#' ([uc_evans_bounds()], [uc_k159_poly_check()],
#' [uc_antidiag_cross_ratio_check()], [uc_spp_witness_check()]) and the Evans
#' 4.2 interval for the ATE (when [uc_certificate_allowed()] permits them for
#' the mode and `pure = FALSE`), a heuristic
#' witness search with \eqn{P(Y(1) = 0) = P(Y(0) = 0) - \delta} imposed
#' (Lean: `inUCModelATE_iff_4d_t_eliminated`), and then, if `certify = TRUE`,
#' [uc_certify()] restricted to realizations with ATE `delta`, with the same
#' escalation to exact arithmetic. A witness must have ATE within `tol_member`
#' of `delta`. `"infeasible"` from the branch-and-bound carries the same
#' guarantee as `"non_member"` in [uc_certify()]: rigorous with certificate
#' `"bnb_exact"`, floating-point with `"bnb"`.
#'
#' @inheritParams uc_membership_check
#' @param delta The ATE value to test, in \eqn{[-1, 1]}.
#' @param mode `"full"`, `"relaxation_126"`, `"decoupled_104"` or `"custom"`,
#'   as in [uc_membership_check()].
#' @return A list with
#'   * `status`: `"feasible"`, `"infeasible"` or `"unknown"`;
#'   * `feasible`: `TRUE`, `FALSE` or `NA`;
#'   * `delta`: the argument;
#'   * `certificate`, `stage`, `margin`, `alpha`, `beta`, `verification`,
#'     `distance_lb`, `budget`: as in [uc_membership_check()]
#'     (`certificate` may also be `"evans"` with stage `"evans_ate_bounds"`
#'     when `delta` is outside the Evans ATE interval);
#'   * `ate_witness`: the ATE of the witness, or `NA`.
#' @references
#' Sihag, S., Patra, P., and Pan, A. K. (2026). Full characterization of
#' classicality in minimal no-input causal network: A noise-robust witness.
#' \doi{10.48550/arXiv.2612.00261}
#' @seealso [uc_ate_bounds()], [uc_ate_gap_certify()]
#' @examples
#' p4545 <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
#' uc_ate_feasible(p4545, 0)$status
#' uc_ate_feasible(p4545, -0.4)[c("status", "certificate")]
#' @export
uc_ate_feasible <- function(p,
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
                            tol_prune = 1e-7,
                            escalate = TRUE,
                            escalate_nodes = 5000L,
                            escalate_time = 300) {
  mode <- match.arg(mode)
  p_in <- p
  p <- .uc_validate_p(p)
  p_cert <- if (exact && inherits(p_in, "bigq")) p_in else p
  if (!is.numeric(delta) || length(delta) != 1L || !is.finite(delta)) {
    stop("delta must be a single finite numeric value.")
  }
  mr <- .uc_mode_rows(mode, cut_rows)
  kind <- mr$kind; rows <- mr$rows
  finish <- function(status, certificate, stage, margin = NA_real_, alpha = NULL, beta = NULL,
                     distance_lb = NA_real_, budget = NULL) {
    list(status = status, feasible = switch(status, feasible = TRUE, infeasible = FALSE, NA),
         delta = delta, certificate = certificate, stage = stage, margin = margin,
         alpha = alpha, beta = beta,
         ate_witness = if (!is.null(beta)) uc_ate_from_beta(beta) else NA_real_,
         verification = if (!is.null(alpha)) uc_verify_witness(p, alpha, beta, rows) else NULL,
         distance_lb = distance_lb, budget = budget)
  }
  if (!exact) {
    fc <- .uc_fast_certificates(p, kind, rows, pure = pure)
    if (!is.null(fc)) return(finish("infeasible", fc$certificate, fc$stage))
    if (uc_certificate_allowed("evans", kind, rows)) {
      ev <- uc_evans_bounds(p)
      if (ev$ok && max(ev$x0$b_lo, ev$x1$b_lo + delta) > min(ev$x0$b_hi, ev$x1$b_hi + delta) + 1e-12) {
        return(finish("infeasible", "evans", "evans_ate_bounds"))
      }
    }
  }
  prob <- .uc_bnb_problem(p, kind, if (kind == "full") NULL else rows)
  hs <- .uc_search_witness(p, rows, prob, n_restarts = n_restarts, seed = seed, delta = delta,
                           tol_member = tol_member)
  if (isTRUE(hs$found)) {
    return(finish("feasible", "witness", paste0("witness:", mode), margin = hs$merit,
                  alpha = hs$cand$alpha, beta = hs$cand$beta))
  }
  if (!certify) return(finish("unknown", NA_character_, paste0("heuristic_only:", mode), margin = hs$merit))
  cr <- uc_certify(p_cert, mode = kind, cut_rows = if (kind == "full") NULL else rows, ate_range = c(delta, delta),
                   max_nodes = max_nodes, time_limit = time_limit, tol_member = tol_member,
                   tol_prune = tol_prune, exact = exact, certificates = FALSE)
  if (cr$status == "unknown" && escalate && (!exact || tol_prune > 1e-11)) {
    cr2 <- uc_certify(if (inherits(p_in, "bigq")) p_in else p, mode = kind,
                      cut_rows = if (kind == "full") NULL else rows, ate_range = c(delta, delta),
                      max_nodes = escalate_nodes, time_limit = escalate_time, tol_member = tol_member,
                      tol_prune = 1e-11, exact = TRUE, certificates = FALSE)
    if (cr2$status != "unknown") cr <- cr2
  }
  status <- switch(cr$status, member = , passes = "feasible", non_member = , fails = "infeasible", "unknown")
  w <- cr$witness
  finish(status, cr$certificate, paste0(if (is.na(cr$certificate)) "unknown" else cr$certificate, ":", mode),
         margin = hs$merit, alpha = w$alpha, beta = w$beta, distance_lb = cr$distance_lb, budget = cr$budget)
}

#' Certify a gap in the ATE identified set
#'
#' Certifies that no UC realization of `p` has its ATE in \eqn{[lo, hi]}, by
#' running [uc_certify()] in full mode with `ate_range = c(lo, hi)` and no
#' closed-form certificates.
#'
#' @inheritParams uc_certify
#' @param lo,hi The ATE interval to exclude.
#' @return A list with
#'   * `status`: `"gap"` (certified: no realization has ATE in the interval;
#'     a proof when `exact = TRUE`), `"not_gap"` (a realization with ATE in
#'     the interval was found), or `"unknown"` (budget exhausted);
#'   * `interval`: `c(lo, hi)`;
#'   * `certify`: the full [uc_certify()] result.
#' @seealso [uc_ate_bounds()], which searches for gaps automatically
#' @examples
#' p4545 <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
#' uc_ate_gap_certify(p4545, -0.7, -0.1)$status
#' @export
uc_ate_gap_certify <- function(p, lo, hi, exact = FALSE, max_nodes = 20000L, time_limit = Inf,
                               tol_member = 1e-10) {
  p_in <- p
  p <- .uc_validate_p(p)
  p_cert <- if (exact && inherits(p_in, "bigq")) p_in else p
  if ((!is.numeric(lo) && !inherits(lo, "bigq")) ||
      (!is.numeric(hi) && !inherits(hi, "bigq")) ||
      length(lo) != 1L || length(hi) != 1L ||
      !is.finite(lo) || !is.finite(hi) || lo > hi) {
    stop("lo and hi must be finite numeric scalars with lo <= hi.")
  }
  cr <- uc_certify(p_cert, ate_range = c(lo, hi), max_nodes = max_nodes, time_limit = time_limit,
                   tol_member = tol_member, exact = exact, certificates = FALSE)
  list(status = switch(cr$status, non_member = "gap", member = "not_gap", "unknown"),
       interval = c(lo, hi), certify = cr)
}

#' Certified bracket for the largest or smallest ATE
#'
#' Brackets the maximum (`side = "upper"`) or minimum (`side = "lower"`) ATE
#' over all UC realizations of `p` between an attained value and a bound.
#'
#' A branch-and-bound over \eqn{(\alpha, \beta)} optimizes the ATE over the
#' McCormick relaxation with the transport constraints imposed exactly.
#' Incumbents come from the exact LP with \eqn{\alpha} fixed and are verified a
#' posteriori, so `inner` is the ATE of a realization (residual at most
#' `tol_member`). `outer` is the relaxation bound at termination: no
#' realization has a more extreme ATE, up to LP tolerance. The search stops
#' when `outer` and `inner` differ by at most `gap_tol` (`complete = TRUE`) or
#' when the budget runs out (`complete = FALSE`, and `outer` is the bound
#' reached).
#'
#' With `exact = TRUE`, a final exact-arithmetic run of [uc_ate_gap_certify()]
#' proves that no realization has an ATE beyond `outer_exact` (`outer`
#' widened by `gap_tol`).
#'
#' The function assumes that `p` is in the model; use [uc_ate_bounds()], which
#' checks membership first, otherwise.
#'
#' @inheritParams uc_certify
#' @param side `"upper"` for the largest ATE, `"lower"` for the smallest.
#' @param gap_tol Target width of the bracket.
#' @param init_witness Optional starting realization `list(alpha = , beta = )`,
#'   for example from [uc_membership_check()].
#' @return A list with
#'   * `side`: the argument;
#'   * `inner`: the ATE of the best realization found (`NA_real_` if no
#'     realization was found within the budget);
#'   * `outer`: the bound on the extreme ATE (`NA_real_` if the root LP failed
#'     or no relaxation box remained feasible);
#'   * `outer_exact`: with `exact = TRUE`, the bound proved in exact
#'     arithmetic, otherwise `NA`;
#'   * `witness`: the realization attaining `inner`: a list with `alpha`,
#'     `beta`, `residual` and `ate`;
#'   * `nodes`: number of boxes expanded;
#'   * `complete`: `FALSE` if the budget ran out.
#' @seealso [uc_ate_bounds()]
#' @examples
#' d <- uc_sample_true(1, alpha_shape = 0.5, seed = 3)
#' b <- uc_ate_bracket(d$p, "upper", gap_tol = 1e-3)
#' c(inner = b$inner, outer = b$outer)
#' @export
uc_ate_bracket <- function(p, side = c("upper", "lower"), gap_tol = 1e-4, max_nodes = 30000L,
                           time_limit = Inf, exact = FALSE, tol_member = 1e-10, init_witness = NULL) {
  side <- match.arg(side)
  sgn <- if (side == "upper") 1 else -1
  p_in <- p
  p <- .uc_validate_p(p)
  p_cert <- if (exact && inherits(p_in, "bigq")) p_in else p
  t_start <- proc.time()[["elapsed"]]
  prob <- .uc_bnb_problem(p, "full")
  nv <- prob$nv
  c_ate <- numeric(nv); c_ate[7] <- -sgn; c_ate[6] <- sgn          # minimize -sgn * (beta3 - beta2)
  e_zero <- list(G = matrix(c(rep(0, 40), rep(1, 16)), 1L), h = 0, cvec = c_ate)   # residual forced to 0
  solve_box <- function(box) .uc_node_lp(prob, box, extra = e_zero)
  value_of <- function(r) -r$obj
  inc <- -Inf; inc_w <- NULL
  if (!is.null(init_witness)) {
    c0 <- .uc_candidate_resid(prob, init_witness$alpha, init_witness$beta)
    v <- sgn * (c0$beta[3] - c0$beta[2])
    if (c0$resid <= tol_member && v > inc) {
      inc <- v; inc_w <- list(alpha = c0$alpha, beta = c0$beta, residual = c0$resid, ate = sgn * v)
    }
  }
  update_incumbent <- function(x) {                   # exact LP with alpha fixed
    alpha <- pmax(0, x[1:4])
    if (sum(alpha) <= 0) return(invisible())
    alpha <- alpha / sum(alpha)
    b <- .uc_full_box(); b$aL <- b$aU <- alpha
    r <- solve_box(b)
    if (r$status != 0L) return(invisible())
    c0 <- .uc_candidate_resid(prob, alpha, r$x[5:8])
    v <- sgn * (c0$beta[3] - c0$beta[2])
    if (c0$resid <= tol_member && v > inc) {
      inc <<- v; inc_w <<- list(alpha = c0$alpha, beta = c0$beta, residual = c0$resid, ate = sgn * v)
    }
  }
  root <- .uc_full_box()
  r0 <- solve_box(root)
  if (r0$status != 0L) {
    return(list(side = side, inner = if (is.finite(inc)) sgn * inc else NA_real_, outer = NA_real_,
                outer_exact = NA_real_, witness = inc_w, nodes = 0L, complete = FALSE))
  }
  boxes <- list(root); xs <- list(r0$x); ub <- value_of(r0); alive <- TRUE
  nodes <- 0L; complete <- TRUE; pruned_ub <- -Inf
  repeat {
    live <- which(alive)
    if (!length(live)) break
    k <- live[which.max(ub[live])]
    if (ub[k] <= inc + gap_tol) break
    if (nodes >= max_nodes || proc.time()[["elapsed"]] - t_start > time_limit) { complete <- FALSE; break }
    alive[k] <- FALSE
    nodes <- nodes + 1L
    box <- boxes[[k]]; x <- xs[[k]]
    update_incumbent(x)
    alpha <- x[1:4]; beta <- x[5:8]
    gap <- abs(matrix(x[9:24], 4, 4) - outer(alpha, beta))
    ij <- arrayInd(which.max(gap), dim(gap)); i <- ij[1]; j <- ij[2]
    split_a <- (box$aU[i] - box$aL[i]) >= (box$bU[j] - box$bL[j])
    if (max(gap) < 1e-12) {                            # relaxation tight: the node optimum is realizable
      if (inc >= ub[k] - gap_tol) { pruned_ub <- max(pruned_ub, ub[k]); next }
      w <- c(box$aU - box$aL, box$bU - box$bL); wi <- which.max(w)
      split_a <- wi <= 4L; i <- if (split_a) wi else 1L; j <- if (split_a) 1L else wi - 4L
    }
    for (sd in 1:2) {
      nb <- box
      if (split_a) {
        mid <- 0.5 * (box$aL[i] + box$aU[i]); if (sd == 1L) nb$aU[i] <- mid else nb$aL[i] <- mid
      } else {
        mid <- 0.5 * (box$bL[j] + box$bU[j]); if (sd == 1L) nb$bU[j] <- mid else nb$bL[j] <- mid
      }
      if (!.uc_box_ok(nb)) next
      r <- solve_box(nb)
      if (r$status == 2L) next                         # no exact transport in this box
      v <- if (r$status == 0L) value_of(r) else ub[k] # LP failure: keep the parent's bound
      if (v <= inc + gap_tol) { pruned_ub <- max(pruned_ub, v); next }
      boxes[[length(boxes) + 1L]] <- nb; xs[[length(xs) + 1L]] <- if (r$status == 0L) r$x else x
      ub <- c(ub, v); alive <- c(alive, TRUE)
    }
  }
  live <- which(alive)
  open_ub <- if (length(live)) max(ub[live]) else -Inf
  outer <- max(open_ub, pruned_ub, inc)
  outer_exact <- NA_real_
  if (exact && is.finite(inc)) {
    thr <- outer + gap_tol
    rng <- if (side == "upper") c(thr, 1) else c(-1, -thr)
    if (thr <= 1) {
      g <- uc_ate_gap_certify(p_cert, rng[1], rng[2], exact = TRUE, tol_member = tol_member)
      if (g$status == "gap") outer_exact <- thr
    } else {
      outer_exact <- 1
    }
  }
  list(side = side,
       inner = if (is.finite(inc)) sgn * inc else NA_real_,
       outer = if (is.finite(outer)) sgn * outer else NA_real_,
       outer_exact = if (is.na(outer_exact)) NA_real_ else sgn * outer_exact,
       witness = inc_w, nodes = nodes, complete = complete)
}

#' Certified bounds on the ATE, with certified gaps
#'
#' Computes the sharp bounds on the average treatment effect
#' \eqn{P(Y(1) = 1) - P(Y(0) = 1)} under the UC model for a distribution `p`,
#' and certifies gaps: intervals of ATE values that no realization attains.
#'
#' The steps are: Evans 4.2 bounds ([uc_evans_ate_bounds()]); a membership
#' check ([uc_membership_check()]), stopping if `p` is not a member; an upper
#' and a lower bracket ([uc_ate_bracket()]); then a grid of `grid_n` ATE values
#' between the inner bounds (plus 0 when it lies inside), each tested with
#' [uc_ate_feasible()]. Each run of consecutive infeasible grid values is
#' submitted to [uc_ate_gap_certify()], first widened to the neighbouring
#' feasible values (less `gap_tol`), then, if that fails, as the run itself.
#'
#' The UC identified set of the ATE need not be an interval (the model is not
#' convex): for `anti_45_45` it is \{-0.8, 0\}, with a certified gap in
#' between. Gaps are found only between grid points, so the absence of a
#' certified gap does not show that the identified set is connected; this is
#' recorded as `connectedness = "not_certified"`.
#'
#' If either [uc_ate_bracket()] call exhausts `max_nodes` before closing the
#' `inner`--`outer` gap to `gap_tol`, `complete` is `FALSE` (with per-side
#' status in `bracket_complete`) and a warning is emitted; in that case `outer`
#' remains valid while `inner` may not be sharp.
#'
#' @inheritParams uc_membership_check
#' @param grid_n Number of grid points between the inner bounds used to look
#'   for gaps.
#' @param gap_tol Tolerance of the ATE brackets and margin of the gap
#'   intervals.
#' @param exact If `TRUE`, certify the outer bounds and the gaps in exact
#'   rational arithmetic.
#' @param max_nodes Node budget of each branch-and-bound run.
#' @return A list with
#'   * `status`, `in_uc`: the membership of `p`, as in
#'     [uc_membership_check()]; the remaining fields are `NA` or empty unless
#'     `status` is `"member"`;
#'   * `evans_bounds`: the Evans 4.2 ATE interval;
#'   * `inner`: the smallest and largest ATE attained by verified
#'     realizations (`NA_real_` for a side if no witness was found);
#'   * `outer`: bounds that no realization exceeds (up to LP tolerance);
#'   * `outer_exact`: with `exact = TRUE`, the outer bounds proved in exact
#'     arithmetic, otherwise `NA`;
#'   * `complete`: `TRUE` if both lower and upper [uc_ate_bracket()] runs
#'     converged within `gap_tol`, `FALSE` if either hit its budget (in which
#'     case a warning is also emitted), or `NA` when `status` is not `"member"`;
#'   * `bracket_complete`: named logical vector `c(lower = , upper = )` giving
#'     the `complete` flag of each bracket;
#'   * `uc_bounds`: equal to `inner`;
#'   * `certified_gaps`: a list of intervals `c(lo, hi)` containing no
#'     attainable ATE;
#'   * `disconnected`: `TRUE` if a certified gap lies strictly between the
#'     inner bounds, which proves that the identified set is not an interval;
#'   * `connectedness`: always `"not_certified"` (see Details);
#'   * `grid`, `grid_status`, `feasible`: the grid values, their
#'     [uc_ate_feasible()] status, and whether each is `"feasible"`;
#'   * `witnesses`: the realizations attaining the lower and upper inner
#'     bounds (`lo`, `hi`).
#' @references
#' Evans, R. J. (2012). Graphical methods for inequality constraints in
#' marginalized DAGs. *IEEE International Workshop on Machine Learning for
#' Signal Processing*. \doi{10.48550/arXiv.1209.2978}
#' @seealso [uc_ate_bracket()], [uc_ate_feasible()], [uc_ate_gap_certify()],
#'   [uc_evans_ate_bounds()]
#' @examples
#' \donttest{
#' # A disconnected identified set: the ATE is either -0.8 or 0
#' p4545 <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
#' b <- uc_ate_bounds(p4545, grid_n = 9)
#' b$inner
#' b$certified_gaps
#' b$disconnected
#' }
#' @export
uc_ate_bounds <- function(p,
                          grid_n = 21L,
                          gap_tol = 1e-4,
                          exact = FALSE,
                          n_restarts = 25L,
                          seed = 42L,
                          max_nodes = 30000L) {
  p_in <- p
  p <- .uc_validate_p(p)
  p_cert <- if (exact && inherits(p_in, "bigq")) p_in else p
  ev <- uc_evans_ate_bounds(p)
  empty <- list(evans_bounds = c(NA_real_, NA_real_), inner = c(NA_real_, NA_real_),
                outer = c(NA_real_, NA_real_), outer_exact = c(NA_real_, NA_real_),
                complete = NA, bracket_complete = c(lower = NA, upper = NA),
                uc_bounds = c(NA_real_, NA_real_), certified_gaps = list(),
                disconnected = FALSE, connectedness = "not_certified", grid = numeric(0),
                grid_status = character(0), feasible = logical(0), witnesses = NULL)
  if (!ev$ok) return(c(list(status = "non_member", in_uc = FALSE), empty))
  mem <- uc_membership_check(p_cert, n_restarts = n_restarts, seed = seed, max_nodes = max_nodes)
  if (mem$status != "member") {
    res <- c(list(status = mem$status, in_uc = mem$in_uc), empty)
    res$evans_bounds <- c(ev$ate_lo, ev$ate_hi)
    return(res)
  }
  w_init <- if (!is.null(mem$alpha) && !is.null(mem$beta)) list(alpha = mem$alpha, beta = mem$beta) else NULL
  hi <- uc_ate_bracket(p_cert, "upper", gap_tol = gap_tol, exact = exact, max_nodes = max_nodes, init_witness = w_init)
  lo <- uc_ate_bracket(p_cert, "lower", gap_tol = gap_tol, exact = exact, max_nodes = max_nodes, init_witness = w_init)
  bracket_complete <- c(lower = isTRUE(lo$complete), upper = isTRUE(hi$complete))
  complete <- all(bracket_complete)
  if (!complete) {
    sides <- names(bracket_complete)[!bracket_complete]
    warning(
      sprintf(
        "uc_ate_bounds(): %s ATE %s did not converge within max_nodes = %.0f; inner bounds may not be sharp (outer bounds remain valid).",
        paste(sides, collapse = " and "),
        if (length(sides) == 1L) "bracket" else "brackets",
        as.numeric(max_nodes)
      ),
      call. = FALSE
    )
  }
  inner <- c(lo$inner, hi$inner)
  if (all(is.finite(inner)) && inner[1] <= inner[2]) {
    grid <- sort(unique(c(seq(inner[1], inner[2], length.out = grid_n),
                          if (inner[1] < 0 && 0 < inner[2]) 0 else numeric(0))))
    gs <- vapply(grid, function(d) {
      if (d == inner[1] || d == inner[2]) return("feasible")
      uc_ate_feasible(p_cert, d, n_restarts = n_restarts, seed = seed, max_nodes = max_nodes)$status
    }, character(1))
  } else {
    grid <- numeric(0)
    gs <- character(0)
  }
  gaps <- list()
  k <- 1L
  while (k <= length(grid)) {
    if (gs[k] != "infeasible") { k <- k + 1L; next }
    a <- k; while (k + 1L <= length(grid) && gs[k + 1L] == "infeasible") k <- k + 1L
    b <- k
    left <- if (a > 1L && gs[a - 1L] == "feasible") grid[a - 1L] else NA_real_
    right <- if (b < length(grid) && gs[b + 1L] == "feasible") grid[b + 1L] else NA_real_
    got <- NULL
    if (!is.na(left) && !is.na(right) && right - left > 2 * gap_tol) {
      g <- uc_ate_gap_certify(p_cert, left + gap_tol, right - gap_tol, exact = exact, max_nodes = max_nodes)
      if (g$status == "gap") got <- c(left + gap_tol, right - gap_tol)
    }
    if (is.null(got)) {
      g <- uc_ate_gap_certify(p_cert, grid[a], grid[b], exact = exact, max_nodes = max_nodes)
      if (g$status == "gap") got <- c(grid[a], grid[b])
    }
    if (!is.null(got)) gaps[[length(gaps) + 1L]] <- got
    k <- k + 1L
  }
  list(status = "member", in_uc = TRUE,
       evans_bounds = c(ev$ate_lo, ev$ate_hi),
       inner = inner,
       outer = c(lo$outer, hi$outer),
       outer_exact = c(lo$outer_exact, hi$outer_exact),
       complete = complete,
       bracket_complete = bracket_complete,
       uc_bounds = inner,
       certified_gaps = gaps,
       disconnected = if (all(is.finite(inner))) {
         any(vapply(gaps, function(g) g[1] > inner[1] && g[2] < inner[2], logical(1)))
       } else {
         FALSE
       },
       connectedness = "not_certified",
       grid = grid, grid_status = gs, feasible = gs == "feasible",
       witnesses = list(lo = lo$witness, hi = hi$witness))
}
