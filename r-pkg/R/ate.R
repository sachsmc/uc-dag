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

.uc_validate_ate <- function(delta, name) {
  if ((!is.numeric(delta) && !inherits(delta, "bigq")) ||
      length(delta) != 1L || !is.finite(delta)) {
    stop(sprintf("%s must be a single finite number.", name))
  }
  delta
}

#' Is a given ATE value compatible with the model?
#'
#' Checks a single effect value, with status `"feasible"`, `"infeasible"`,
#' or `"unknown"`. The default positive verdict uses a witness within
#' `tol_member` of the observed law and the requested effect. Exact mode
#' requires a rational witness of both the law and the effect for a positive
#' verdict. A query can remain unknown within budget.
#'
#' @inheritParams uc_membership_check
#' @param delta A single finite numeric or `gmp::bigq` effect value. Pass a
#'   rational value to specify the exact target in exact mode.
#' @param mode `"full"`, `"relaxation_126"`, `"decoupled_104"` or `"custom"`.
#' @return A list with `status`, `feasible`, `delta`, `certificate`,
#'   `stage`, `evidence`, `exact_target`, `proof`, and witness and budget
#'   details. `rational_witness` holds the exact witness when available.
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
                            escalate_time = 300,
                            return_proof = FALSE) {
  leave <- .uc_enter(p, exact)
  on.exit(leave(), add = TRUE)
  mode <- match.arg(mode)
  remaining <- .uc_deadline(time_limit)
  p_in <- p
  p <- .uc_validate_p(p)
  p_cert <- p_in
  delta <- .uc_validate_ate(delta, "delta")
  delta_q <- gmp::as.bigq(delta)
  mr <- .uc_mode_rows(mode, cut_rows)
  kind <- mr$kind; rows <- mr$rows
  finish <- function(status, certificate, stage, margin = NA_real_, alpha = NULL, beta = NULL,
                     distance_lb = NA_real_, budget = NULL, verification = NULL,
                     exact_target = NULL, proof = NULL, rational_witness = NULL) {
    if (is.null(verification) && !is.null(alpha)) verification <- uc_verify_witness(p, alpha, beta, rows)
    list(status = status, feasible = switch(status, feasible = TRUE, infeasible = FALSE, NA),
         delta = delta, certificate = certificate, stage = stage, margin = margin,
         evidence = .uc_evidence(status, certificate), exact_target = exact_target, proof = proof,
         rational_witness = rational_witness,
         alpha = alpha, beta = beta,
         ate_witness = if (!is.null(beta)) uc_ate_from_beta(beta) else NA_real_,
         verification = verification,
         distance_lb = distance_lb, budget = budget)
  }
  if (remaining() <= 0) return(finish("unknown", NA_character_, "time_limit"))
  if (!exact) {
    fc <- .uc_fast_certificates(p_in, kind, rows, pure = pure)
    if (!is.null(fc)) {
      return(finish("infeasible", fc$certificate, fc$stage,
                    exact_target = .uc_as_exact_p(if (inherits(p_in, "bigq")) p_in else p)))
    }
  }
  target <- if (inherits(p_in, "bigq")) p_in else if (exact) .uc_as_exact_p(p) else NULL
  prob <- .uc_bnb_problem(p, kind, if (kind == "full") NULL else rows, p_exact = target)
  hs <- .uc_search_witness(p, rows, prob, n_restarts = n_restarts, seed = seed, delta = as.numeric(delta),
                           tol_member = tol_member, remaining = remaining)
  if (isTRUE(hs$found) && !exact) {
    return(finish("feasible", "witness", paste0("witness:", mode), margin = hs$merit,
                  alpha = hs$cand$alpha, beta = hs$cand$beta, verification = hs$cand$verification))
  }
  if (isTRUE(hs$found) && exact && remaining() > 0) {
    w <- .uc_exact_candidate(prob, hs$cand$alpha, hs$cand$beta, ate_range = rep(delta_q, 2))
    if (!is.null(w)) {
      return(finish("feasible", "rational_witness", paste0("rational_witness:", mode), margin = hs$merit,
                    alpha = as.numeric(w$alpha), beta = as.numeric(w$beta),
                    exact_target = w$target, rational_witness = w))
    }
  }
  if (!certify) return(finish("unknown", NA_character_, paste0("heuristic_only:", mode), margin = hs$merit))
  cr <- uc_certify(p_cert, mode = kind, cut_rows = if (kind == "full") NULL else rows,
                   ate_range = rep(delta_q, 2), max_nodes = max_nodes, time_limit = remaining(),
                   tol_member = tol_member, tol_prune = tol_prune, exact = exact, certificates = FALSE,
                   require_exact_witness = exact, return_proof = exact && return_proof)
  if (cr$status == "unknown" && escalate && remaining() > 0 && (!exact || tol_prune > 1e-11)) {
    cr2 <- uc_certify(p_cert, mode = kind, cut_rows = if (kind == "full") NULL else rows,
                      ate_range = rep(delta_q, 2), max_nodes = min(max_nodes, escalate_nodes),
                      time_limit = min(remaining(), escalate_time), tol_member = tol_member,
                      tol_prune = 1e-11, exact = TRUE, certificates = FALSE,
                      require_exact_witness = exact, return_proof = return_proof)
    if (cr2$status != "unknown") cr <- cr2
  }
  status <- switch(cr$status, member = , passes = "feasible", non_member = , fails = "infeasible", "unknown")
  w <- cr$witness
  finish(status, cr$certificate, paste0(if (is.na(cr$certificate)) "unknown" else cr$certificate, ":", mode),
         margin = hs$merit, alpha = if (!is.null(w)) as.numeric(w$alpha),
         beta = if (!is.null(w)) as.numeric(w$beta), distance_lb = cr$distance_lb, budget = cr$budget,
         verification = w$verification, exact_target = cr$exact_target, proof = cr$proof,
         rational_witness = if (identical(cr$certificate, "rational_witness")) w else NULL)
}

#' Certify a gap in the ATE identified set
#'
#' Certifies that no UC realization of `p` has its ATE in \eqn{[lo, hi]}, by
#' running [uc_certify()] in full mode with `ate_range = c(lo, hi)` and no
#' closed-form certificates.
#'
#' @inheritParams uc_certify
#' @param lo,hi Numeric or `gmp::bigq` endpoints of the ATE interval to exclude.
#' @return A list with `status` (`"gap"`, `"not_gap"` or `"unknown"`),
#'   `interval`, `interval_exact` when exact mode is requested, `evidence`,
#'   and the full `certify` result. A gap is verified in rational arithmetic
#'   in exact mode. A positive counterexample in exact mode carries a
#'   rational witness for the target law and effect range.
#' @seealso [uc_ate_bounds()], which searches for gaps automatically
#' @examples
#' p4545 <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
#' uc_ate_gap_certify(p4545, -0.7, -0.1)$status
#' @export
uc_ate_gap_certify <- function(p, lo, hi, exact = FALSE, max_nodes = 20000L, time_limit = Inf,
                               tol_member = 1e-10, return_proof = FALSE) {
  leave <- .uc_enter(p, exact)
  on.exit(leave(), add = TRUE)
  lo <- gmp::as.bigq(.uc_validate_ate(lo, "lo"))
  hi <- gmp::as.bigq(.uc_validate_ate(hi, "hi"))
  if (lo > hi) stop("lo and hi must be finite numeric scalars with lo <= hi.")
  cr <- uc_certify(p, ate_range = c(lo, hi), max_nodes = max_nodes, time_limit = time_limit,
                   tol_member = tol_member, tol_prune = if (exact) 1e-11 else 1e-7,
                   exact = exact, certificates = FALSE, return_proof = return_proof,
                   require_exact_witness = exact)
  list(status = switch(cr$status, non_member = "gap", member = "not_gap", "unknown"),
       interval = as.numeric(c(lo, hi)), interval_exact = if (exact) c(lo, hi) else NULL,
       evidence = cr$evidence, certify = cr)
}

#' Certified bracket for the largest or smallest ATE
#'
#' Searches for the largest or smallest compatible ATE. The numerical
#' search returns `inner_approx` from a tolerance witness and `outer` from
#' floating-point LP relaxations. The latter is a numerical estimate.
#'
#' With `exact = TRUE`, the function independently tries to recover an exact
#' rational witness and to verify a one-sided bound. The numerical search
#' guides this verification. Exact-mode completion requires an attained
#' endpoint and a verified bound within `gap_tol`. A rational witness is
#' sufficient for exact attainment. Failure to recover one can leave the
#' endpoint unresolved.
#'
#' This function assumes compatibility. Use [uc_ate_bounds()] for a search
#' that checks membership first.
#'
#' @inheritParams uc_certify
#' @param side `"upper"` for the largest ATE or `"lower"` for the smallest.
#' @param gap_tol Target width of the bracket.
#' @param init_witness Optional starting candidate `list(alpha = ..., beta = ...)`.
#' @return A list with `side`, `inner`, `inner_approx`, `outer`,
#'   `outer_exact`, `inner_rational`, `outer_rational`, `witness`,
#'   `approximate_witness`, `exact_target`, `outer_proof`, `nodes`,
#'   `complete` and `numerical_complete`. In default mode `inner` is numerical.
#'   In exact mode it displays `inner_rational` when available. `outer_exact`
#'   is an outward-rounded display of `outer_rational`. A missing endpoint or
#'   bound is represented by `NA` in the numeric fields.
#' @seealso [uc_ate_bounds()]
#' @examples
#' d <- uc_sample_true(1, alpha_shape = 0.5, seed = 3)
#' b <- uc_ate_bracket(d$p, "upper", gap_tol = 1e-3)
#' c(inner = b$inner, outer = b$outer)
#' @export
uc_ate_bracket <- function(p, side = c("upper", "lower"), gap_tol = 1e-4, max_nodes = 30000L,
                           time_limit = Inf, exact = FALSE, tol_member = 1e-10, init_witness = NULL,
                           return_proof = FALSE) {
  leave <- .uc_enter(p, exact)
  on.exit(leave(), add = TRUE)
  side <- match.arg(side)
  sgn <- if (side == "upper") 1 else -1
  remaining <- .uc_deadline(time_limit)
  gap_tol <- .uc_nonnegative_scalar(gap_tol, "gap_tol")
  max_nodes <- .uc_nonnegative_scalar(max_nodes, "max_nodes", allow_inf = TRUE, whole = TRUE)
  p_in <- p
  p <- .uc_validate_p(p)
  target <- if (exact) .uc_as_exact_p(if (inherits(p_in, "bigq")) p_in else p) else NULL
  prob <- .uc_bnb_problem(p, "full", p_exact = target)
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
  finish <- function(outer, nodes, numerical_complete) {
    approximate <- if (is.finite(inc)) sgn * inc else NA_real_
    w <- NULL
    bound <- NULL
    proof <- NULL
    if (exact && remaining() > 0) {
      q <- gmp::as.bigq
      candidates <- if (identical(inc_w, init_witness)) list(inc_w) else list(inc_w, init_witness)
      for (candidate in candidates) {
        if (is.null(candidate) || remaining() <= 0) next
        recovered <- .uc_exact_candidate(prob, candidate$alpha, candidate$beta, side = sgn)
        if (!is.null(recovered) && (is.null(w) || sgn * recovered$ate > sgn * w$ate)) w <- recovered
      }
      close_at <- if (!is.null(w)) sgn * w$ate + q(gap_tol) else NULL
      wide_at <- if (is.finite(outer)) q(outer) + q(gap_tol) else NULL
      thresholds <- if (is.null(close_at)) wide_at else {
        if (!is.null(wide_at) && wide_at > close_at) c(close_at, wide_at) else close_at
      }
      for (k in seq_along(thresholds)) {
        threshold <- thresholds[k]
        if (threshold >= 1) {
          bound <- q(sgn)
          break
        }
        if (remaining() <= 0) break
        rng <- if (sgn == 1) c(threshold, q(1)) else c(q(-1), -threshold)
        result <- uc_ate_gap_certify(target, rng[1], rng[2], exact = TRUE,
                                     max_nodes = max_nodes, time_limit = remaining(),
                                     tol_member = tol_member, return_proof = return_proof)
        if (result$status == "gap") {
          bound <- sgn * threshold
          proof <- result$certify$proof
          break
        }
      }
    }
    outer_exact <- if (is.null(bound)) NA_real_ else as.numeric(bound)
    if (!is.null(bound) && sgn * gmp::as.bigq(outer_exact) < sgn * bound) {
      outer_exact <- outer_exact + sgn * .Machine$double.eps
    }
    complete <- if (!exact) numerical_complete else {
      !is.null(w) && !is.null(bound) && sgn * (bound - w$ate) <= gmp::as.bigq(gap_tol)
    }
    inner <- if (!exact) approximate else if (is.null(w)) NA_real_ else as.numeric(w$ate)
    list(side = side, inner = inner, inner_approx = approximate,
         outer = if (is.finite(outer)) sgn * outer else NA_real_,
         outer_exact = outer_exact, outer_rational = bound, inner_rational = w$ate,
         witness = if (exact) w else inc_w, approximate_witness = inc_w,
         exact_target = target, outer_proof = proof,
         nodes = nodes, complete = complete, numerical_complete = numerical_complete)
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
  if (remaining() <= 0) return(finish(NA_real_, 0L, FALSE))
  r0 <- solve_box(root)
  if (r0$status != 0L) {
    return(finish(NA_real_, 0L, FALSE))
  }
  boxes <- list(root); xs <- list(r0$x); ub <- value_of(r0); alive <- TRUE
  nodes <- 0L; complete <- TRUE; pruned_ub <- -Inf
  repeat {
    live <- which(alive)
    if (!length(live)) break
    k <- live[which.max(ub[live])]
    if (ub[k] <= inc + gap_tol) break
    if (nodes >= max_nodes || remaining() <= 0) { complete <- FALSE; break }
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
    for (nb in .uc_split_box(box, if (split_a) i else j + 4L)) {
      if (remaining() <= 0) {
        complete <- FALSE
        pruned_ub <- max(pruned_ub, ub[k])
        break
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
  finish(outer, nodes, complete && is.finite(inc))
}

#' Certified bounds on the ATE, with certified gaps
#'
#' Checks compatibility and searches for extreme ATE values and possible
#' gaps in between. The two [uc_ate_bracket()] calls handle the extreme values.
#' Numerical checks at individual ATE values propose candidate gaps. Each
#' reported rational gap is verified with [uc_ate_gap_certify()].
#'
#' `disconnected` is true only when a rational refutation excludes an interval
#' strictly between two rational witnesses for the same law. It is false when
#' the search has found no such proof. `connectedness` is always
#' `"not_certified"`.
#'
#' With `exact = TRUE`, the membership stage requires rational attainment and
#' the ATE brackets distinguish exact results from numerical proposals.
#' `complete` refers to numerical convergence in default mode and to an
#' exact bracket of the requested width in exact mode. A warning identifies
#' sides that did not converge.
#'
#' @inheritParams uc_membership_check
#' @param grid_n Number of candidate ATE values to test between the endpoints.
#'   Use zero to skip gap discovery.
#' @param gap_tol Width requested of each bracket and margin for widening gaps.
#' @param exact Use rational attainment and exclusion checks. A double `p` is
#'   read as the rational law with exactly its binary64 values (see
#'   [uc_certify()]); pass a [gmp::bigq] vector for a decimal law.
#' @param max_nodes Maximum box expansions per branch-and-bound search.
#' @param time_limit Shared elapsed-time budget in seconds. Individual solver
#'   calls can finish after the deadline.
#' @param return_proof Retain available rational refutation proofs, including
#'   for gaps and outer bounds.
#' @return Membership `status`, `in_uc` and evidence. For a compatible law the
#'   result also contains `evans_bounds`, numeric and rational endpoint fields
#'   as in [uc_ate_bracket()], `complete`, `bracket_complete`, and
#'   `numerical_complete`. `uc_bounds` is an alias for `inner`. Gap results
#'   appear in `numerical_gaps`, `certified_gaps`, and `rational_gaps`.
#'   `rational_witnesses` records exact support for endpoint and gap claims.
#'   The `grid`, `grid_status` and `feasible` fields summarize numerical gap
#'   discovery. With `return_proof = TRUE`, `outer_proofs` and `gap_proofs`
#'   retain the relevant rational search partitions.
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
                          max_nodes = 30000L,
                          time_limit = Inf,
                          tol_member = 1e-10,
                          return_proof = FALSE) {
  leave <- .uc_enter(p, exact)
  on.exit(leave(), add = TRUE)
  remaining <- .uc_deadline(time_limit)
  grid_n <- .uc_nonnegative_scalar(grid_n, "grid_n", whole = TRUE)
  gap_tol <- .uc_nonnegative_scalar(gap_tol, "gap_tol")
  max_nodes <- .uc_nonnegative_scalar(max_nodes, "max_nodes", allow_inf = TRUE, whole = TRUE)
  tol_member <- .uc_nonnegative_scalar(tol_member, "tol_member")
  p_in <- p
  p <- .uc_validate_p(p)
  target <- .uc_as_exact_p(if (inherits(p_in, "bigq")) p_in else p)
  ev <- uc_evans_ate_bounds(p_in)
  empty <- list(evans_bounds = c(NA_real_, NA_real_), inner = c(NA_real_, NA_real_),
                inner_approx = c(NA_real_, NA_real_), inner_rational = NULL,
                outer = c(NA_real_, NA_real_), outer_exact = c(NA_real_, NA_real_),
                outer_rational = NULL, outer_proofs = NULL, gap_proofs = list(),
                complete = NA, bracket_complete = c(lower = NA, upper = NA),
                numerical_complete = NA, uc_bounds = c(NA_real_, NA_real_),
                certified_gaps = list(), rational_gaps = list(), numerical_gaps = list(),
                disconnected = FALSE, connectedness = "not_certified", grid = numeric(0),
                grid_status = character(0), feasible = logical(0), witnesses = NULL,
                approximate_witnesses = NULL, rational_witnesses = NULL)
  empty$evans_bounds <- c(ev$ate_lo, ev$ate_hi)
  if (exact && remaining() > 0 && !uc_antidiag_cross_ratio_check(target, tol = 0)$ok) {
    return(c(list(status = "non_member", in_uc = FALSE, certificate = "cross_ratio",
                  evidence = "rational_refutation", exact_target = target, proof = NULL), empty))
  }
  mem <- uc_membership_check(p_in, n_restarts = n_restarts, seed = seed, max_nodes = max_nodes,
                             time_limit = remaining(), tol_member = tol_member, exact = exact,
                             require_exact_witness = exact, return_proof = return_proof)
  result <- mem[c("status", "in_uc", "certificate", "evidence", "exact_target", "proof")]
  if (mem$status != "member") {
    return(c(result, empty))
  }
  w_init <- if (exact) mem$rational_witness else mem[c("alpha", "beta")]
  hi <- uc_ate_bracket(p_in, "upper", gap_tol = gap_tol, exact = exact, max_nodes = max_nodes,
                       time_limit = remaining(), tol_member = tol_member, init_witness = w_init,
                       return_proof = return_proof)
  lo <- uc_ate_bracket(p_in, "lower", gap_tol = gap_tol, exact = exact, max_nodes = max_nodes,
                       time_limit = remaining(), tol_member = tol_member, init_witness = w_init,
                       return_proof = return_proof)
  bracket_complete <- c(lower = isTRUE(lo$complete), upper = isTRUE(hi$complete))
  complete <- all(bracket_complete)
  if (!complete) {
    sides <- names(bracket_complete)[!bracket_complete]
    warning(
      sprintf(
        "uc_ate_bounds(): %s ATE %s did not converge at the requested tolerance and budget (max_nodes = %.0f).",
        paste(sides, collapse = " and "),
        if (length(sides) == 1L) "bracket" else "brackets",
        as.numeric(max_nodes)
      ),
      call. = FALSE
    )
  }
  inner <- c(lo$inner, hi$inner)
  if (grid_n > 0 && all(is.finite(inner)) && inner[1] <= inner[2]) {
    grid <- sort(unique(c(seq(inner[1], inner[2], length.out = grid_n),
                          if (inner[1] < 0 && 0 < inner[2]) 0 else numeric(0))))
    gs <- vapply(grid, function(d) {
      if (d == inner[1] || d == inner[2]) return("feasible")
      if (remaining() <= 0) return("unknown")
      # This scan proposes intervals. Confirm each candidate gap separately.
      uc_ate_feasible(p_in, d, n_restarts = n_restarts, seed = seed, max_nodes = max_nodes,
                      time_limit = remaining(), tol_member = tol_member)$status
    }, character(1))
  } else {
    grid <- numeric(0)
    gs <- character(0)
  }
  gaps <- list()
  rational_gaps <- list()
  numerical_gaps <- list()
  gap_proofs <- list()
  w_lo <- if (exact) lo$witness else NULL
  w_hi <- if (exact) hi$witness else NULL
  tried_rational_endpoints <- exact
  disconnected <- FALSE
  k <- 1L
  while (k <= length(grid) && remaining() > 0) {
    if (gs[k] != "infeasible") { k <- k + 1L; next }
    a <- k; while (k + 1L <= length(grid) && gs[k + 1L] == "infeasible") k <- k + 1L
    b <- k
    left <- if (a > 1L && gs[a - 1L] == "feasible") grid[a - 1L] else NA_real_
    right <- if (b < length(grid) && gs[b + 1L] == "feasible") grid[b + 1L] else NA_real_
    queries <- list(grid[c(a, b)])
    if (!is.na(left) && !is.na(right) && right - left > 2 * gap_tol) {
      queries <- c(list(c(left + gap_tol, right - gap_tol)), queries)
    }
    for (interval in queries) {
      if (remaining() <= 0) break
      g <- uc_ate_gap_certify(p_in, interval[1], interval[2], exact = exact, max_nodes = max_nodes,
                              time_limit = remaining(), tol_member = tol_member,
                              return_proof = exact && return_proof)
      if (g$status != "gap") next
      if (!exact) {
        numerical_gaps[[length(numerical_gaps) + 1L]] <- interval
        if (!tried_rational_endpoints && remaining() > 0) {
          prob <- .uc_bnb_problem(p, "full", p_exact = target)
          w_lo <- .uc_exact_candidate(prob, lo$witness$alpha, lo$witness$beta, side = -1)
          if (remaining() > 0) {
            w_hi <- .uc_exact_candidate(prob, hi$witness$alpha, hi$witness$beta, side = 1)
          }
          tried_rational_endpoints <- TRUE
        }
        if (is.null(w_lo) || is.null(w_hi) || w_lo$ate >= interval[1] ||
            w_hi$ate <= interval[2] || remaining() <= 0) break
        g <- uc_ate_gap_certify(target, interval[1], interval[2], exact = TRUE,
                                max_nodes = max_nodes, time_limit = remaining(),
                                tol_member = tol_member, return_proof = return_proof)
      }
      if (g$status != "gap") next
      gaps[[length(gaps) + 1L]] <- interval
      rational_gaps[[length(rational_gaps) + 1L]] <- g$interval_exact
      gap_proofs <- c(gap_proofs, list(g$certify$proof))
      if (!is.null(w_lo) && !is.null(w_hi) &&
          w_lo$ate < g$interval_exact[1] && g$interval_exact[2] < w_hi$ate) disconnected <- TRUE
      break
    }
    k <- k + 1L
  }
  c(result, list(
       evans_bounds = c(ev$ate_lo, ev$ate_hi),
       inner = inner, inner_approx = c(lo$inner_approx, hi$inner_approx),
       inner_rational = list(lo$inner_rational, hi$inner_rational),
       outer = c(lo$outer, hi$outer),
       outer_exact = c(lo$outer_exact, hi$outer_exact),
       outer_rational = list(lo$outer_rational, hi$outer_rational),
       outer_proofs = list(lo$outer_proof, hi$outer_proof), gap_proofs = gap_proofs,
       complete = complete,
       bracket_complete = bracket_complete,
       numerical_complete = lo$numerical_complete && hi$numerical_complete,
       uc_bounds = inner,
       certified_gaps = gaps, rational_gaps = rational_gaps, numerical_gaps = numerical_gaps,
       disconnected = disconnected,
       connectedness = "not_certified",
       grid = grid, grid_status = gs, feasible = gs == "feasible",
       witnesses = list(lo = lo$witness, hi = hi$witness),
       approximate_witnesses = list(lo = lo$approximate_witness, hi = hi$approximate_witness),
       rational_witnesses = list(lo = w_lo, hi = w_hi)))
}
