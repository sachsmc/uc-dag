# Elimination of the counterfactual couplings (s, t) for fixed interventional marginals.

#' Decide the cuts for fixed interventional marginals
#'
#' For fixed interventional marginals \eqn{(a_0, a_1, b_0, b_1)}, decides
#' whether some pair of counterfactual couplings \eqn{(s, t)} makes the
#' response-type distributions satisfy the cuts in `cut_rows`.
#'
#' The marginals are \eqn{a_\xi = P(Z(\xi) = 0)} and
#' \eqn{b_\xi = P(Y(\xi) = 0)}, and the response-type distributions are
#' \deqn{\alpha = (s,\ a_1 - s,\ a_0 - s,\ 1 - a_0 - a_1 + s),\qquad
#'       \beta = (t,\ b_1 - t,\ b_0 - t,\ 1 - b_0 - b_1 + t),}
#' with \eqn{s \in [\max(0, a_0 + a_1 - 1), \min(a_0, a_1)]} and \eqn{t} in the
#' analogous interval. For fixed \eqn{s} each cut is linear in \eqn{t}, so
#' \eqn{t} is eliminated by intersecting intervals (Lean:
#' `binary_UC_iff_5d_t_eliminated`). The remaining one-dimensional question in
#' \eqn{s} is settled by evaluating the interval endpoints, the points where a
#' \eqn{t}-coefficient changes sign, and the roots of the pairwise crossings of
#' the \eqn{t}-bounds (quadratics in \eqn{s}).
#'
#' The algorithm is exact, but it runs in floating point: a cut counts as
#' satisfied when its slack is at least `-tol`. It is a building block of the
#' heuristic witness search in [uc_membership_check()]; it does not decide
#' membership on its own, since \eqn{(a_0, a_1, b_0, b_1)} must also be found.
#'
#' @inheritParams uc_evans_bounds
#' @param a0,a1 \eqn{P(Z(0) = 0)} and \eqn{P(Z(1) = 0)}.
#' @param b0,b1 \eqn{P(Y(0) = 0)} and \eqn{P(Y(1) = 0)}.
#' @param cut_rows Rows of [uc_build_cuts()] to impose; `NULL` for all 204.
#' @param tol Feasibility tolerance on the cut slacks.
#' @return A list with
#'   * `ok`: `TRUE` if a feasible \eqn{(s, t)} was found;
#'   * `margin`: the best value found of the smallest slack (the width of the
#'     feasible \eqn{t}-interval); negative when infeasible;
#'   * `s`, `t`: the best point found (`NA` when the coupling intervals are
#'     empty or a pure-\eqn{s} cut already fails).
#' @seealso [uc_build_cuts()], [uc_evans_bounds()] (whose intervals bound
#'   \eqn{b_0, b_1})
#' @examples
#' p <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
#' # A realization of anti_45_45 has alpha = (0.5, 0, 0, 0.5), beta = (0, 0.9, 0.1, 0):
#' uc_exact_st_check(p, a0 = 0.5, a1 = 0.5, b0 = 0.1, b1 = 0.9)
#' @export
uc_exact_st_check <- function(p, a0, a1, b0, b1, cut_rows = NULL, tol = 1e-10) {
  p <- .uc_validate_p(p)
  cuts <- uc_build_cuts()
  cut_rows <- if (is.null(cut_rows)) seq_len(nrow(cuts$P)) else .uc_validate_cut_rows(cut_rows, nrow(cuts$P))
  .uc_exact_st_check_impl(p, a0, a1, b0, b1, cut_rows, tol, cuts)
}

.uc_exact_st_check_impl <- function(p, a0, a1, b0, b1, cut_rows, tol = 1e-10, cuts = uc_build_cuts()) {
  s_lo <- max(0, a0 + a1 - 1); s_hi <- min(a0, a1)
  t_lo0 <- max(0, b0 + b1 - 1); t_hi0 <- min(b0, b1)
  if (s_lo > s_hi + tol || t_lo0 > t_hi0 + tol) {
    return(list(ok = FALSE, margin = min(s_hi - s_lo, t_hi0 - t_lo0), s = NA_real_, t = NA_real_))
  }

  M_sub <- cuts$M[cut_rows, , drop = FALSE]
  lhs_p <- as.numeric(cuts$P[cut_rows, , drop = FALSE] %*% p)
  alpha0 <- c(0, a1, a0, 1 - a0 - a1)
  beta0 <- c(0, b1, b0, 1 - b0 - b1)
  v_st <- c(1, -1, -1, 1)

  A0 <- as.numeric(M_sub %*% as.numeric(outer(alpha0, beta0)))
  B0 <- as.numeric(M_sub %*% as.numeric(outer(v_st, beta0)))
  C0 <- as.numeric(M_sub %*% as.numeric(outer(alpha0, v_st)))
  D0 <- as.numeric(M_sub %*% as.numeric(outer(v_st, v_st)))

  n0 <- lhs_p - A0; n1 <- -B0
  q0 <- C0; q1 <- D0

  pure_s <- which(abs(q0) < 1e-13 & abs(q1) < 1e-13)
  pure_m <- Inf
  for (k in pure_s) {
    if (abs(n1[k]) < 1e-13) {
      pure_m <- min(pure_m, n0[k])
      if (n0[k] < -tol) return(list(ok = FALSE, margin = n0[k], s = NA_real_, t = NA_real_))
    } else if (-n1[k] > 0) {
      s_hi <- min(s_hi, -n0[k] / n1[k])
    } else {
      s_lo <- max(s_lo, -n0[k] / n1[k])
    }
  }
  if (s_lo > s_hi + tol) {
    return(list(ok = FALSE, margin = s_hi - s_lo, s = NA_real_, t = NA_real_))
  }

  eval_at_s <- function(s) {
    sl <- q0 + q1 * s
    num <- n0 + n1 * s
    t_lo <- t_lo0; t_hi <- t_hi0; zm <- pure_m
    z_idx <- abs(sl) < 1e-13
    if (any(z_idx)) zm <- min(zm, num[z_idx])
    u_idx <- sl > 1e-13
    if (any(u_idx)) t_hi <- min(t_hi, num[u_idx] / sl[u_idx])
    l_idx <- sl < -1e-13
    if (any(l_idx)) t_lo <- max(t_lo, num[l_idx] / sl[l_idx])
    list(margin = min(zm, t_hi - t_lo), t = 0.5 * (max(t_lo0, min(t_lo, t_hi)) + min(t_hi0, max(t_lo, t_hi))))
  }

  solve_quad_vec <- function(a, b, c) {
    roots <- numeric(0)
    lin <- abs(a) < 1e-13 & abs(b) > 1e-13
    if (any(lin)) roots <- c(roots, -c[lin] / b[lin])
    q <- abs(a) >= 1e-13
    if (any(q)) {
      disc <- b[q]^2 - 4 * a[q] * c[q]
      ok <- disc >= -1e-12
      if (any(ok)) {
        sd <- sqrt(pmax(0, disc[ok]))
        aa <- a[q][ok]; bb <- b[q][ok]
        roots <- c(roots, (-bb - sd) / (2 * aa), (-bb + sd) / (2 * aa))
      }
    }
    roots
  }

  nz_D <- which(abs(q1) > 1e-13)
  den_pts <- c(s_lo, s_hi)
  if (length(nz_D) > 0) {
    rr <- -q0[nz_D] / q1[nz_D]
    den_pts <- c(den_pts, rr[rr > s_lo & rr < s_hi])
  }
  den_pts <- sort(unique(round(den_pts, 13)))

  best_m <- -Inf; best_s <- NA_real_; best_t <- NA_real_
  for (s in den_pts) {
    ev <- eval_at_s(s)
    if (ev$margin > best_m) { best_m <- ev$margin; best_s <- s; best_t <- ev$t }
    if (best_m >= -tol) return(list(ok = TRUE, margin = best_m, s = best_s, t = best_t))
  }

  for (idx in seq_len(length(den_pts) - 1L)) {
    u <- den_pts[idx]; v <- den_pts[idx + 1L]
    if (v - u < 1e-13) next
    s_mid <- 0.5 * (u + v)
    ev_mid <- eval_at_s(s_mid)
    if (ev_mid$margin > best_m) { best_m <- ev_mid$margin; best_s <- s_mid; best_t <- ev_mid$t }
    if (best_m >= -tol) return(list(ok = TRUE, margin = best_m, s = best_s, t = best_t))

    sl_mid <- q0 + q1 * s_mid
    U_idx <- which(sl_mid > 1e-13)
    L_idx <- which(sl_mid < -1e-13)

    U_n0 <- c(n0[U_idx], t_hi0); U_n1 <- c(n1[U_idx], 0)
    U_q0 <- c(q0[U_idx], 1); U_q1 <- c(q1[U_idx], 0)
    L_n0 <- c(n0[L_idx], t_lo0); L_n1 <- c(n1[L_idx], 0)
    L_q0 <- c(q0[L_idx], 1); L_q1 <- c(q1[L_idx], 0)

    nu <- length(U_n0); nl <- length(L_n0)
    ii <- rep(seq_len(nl), each = nu); jj <- rep(seq_len(nu), times = nl)
    ca <- L_n1[ii] * U_q1[jj] - U_n1[jj] * L_q1[ii]
    cb <- L_n0[ii] * U_q1[jj] + L_n1[ii] * U_q0[jj] - U_n0[jj] * L_q1[ii] - U_n1[jj] * L_q0[ii]
    cc <- L_n0[ii] * U_q0[jj] - U_n0[jj] * L_q0[ii]
    cand_s <- solve_quad_vec(ca, cb, cc)
    cand_s <- cand_s[cand_s > u & cand_s < v]
    for (s in cand_s) {
      ev <- eval_at_s(s)
      if (ev$margin > best_m) { best_m <- ev$margin; best_s <- s; best_t <- ev$t }
      if (best_m >= -tol) return(list(ok = TRUE, margin = best_m, s = best_s, t = best_t))
    }
  }
  list(ok = (best_m >= -tol), margin = best_m, s = best_s, t = best_t)
}
