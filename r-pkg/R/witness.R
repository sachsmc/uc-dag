# Witness verification and the heuristic witness search.

#' Verify a candidate realization
#'
#' Checks a pair of response-type distributions \eqn{(\alpha, \beta)} against
#' the cuts and by solving the transport problem directly.
#'
#' `alpha` and `beta` are clipped at zero and normalized. The transport LP
#' looks for a split of each cell of \eqn{M = \alpha \beta^\top} between
#' \eqn{X = 0} and \eqn{X = 1} whose induced distribution `p_hat` is as close
#' to `p` as possible in the sup norm (solved with [lpSolve::lp()]). The pair is
#' a realization of `p` when `cut_violation <= 0` and `lp_l_inf_error` is 0,
#' both up to floating-point error.
#'
#' @inheritParams uc_evans_bounds
#' @param alpha Length-4 distribution of the response function of \eqn{Z}
#'   (index \eqn{1 + r(0) + 2 r(1)}).
#' @param beta Length-4 distribution of the response function of \eqn{Y}.
#' @param cut_rows Rows of [uc_build_cuts()] used for `cut_violation`; `NULL`
#'   for all 204. The transport LP always uses the full model.
#' @return A list with
#'   * `cut_violation`: the largest left-hand side minus right-hand side over
#'     the cuts in `cut_rows` (\eqn{\le 0} when all hold);
#'   * `lp_l_inf_error`: \eqn{\max_c |\hat p_c - p_c|} for the transport plan
#'     found (`Inf` if verification failed);
#'   * `p_hat`: the distribution induced by that transport plan (`NULL` if
#'     verification failed);
#'   * `q_x0`: the length-16 vector of \eqn{P(X = 0 \mid R_Z = i, R_Y = j)}
#'     at index \eqn{i + 4(j - 1)} (0.5 where \eqn{M_{ij} = 0}; `NULL` if
#'     verification failed).
#'
#'   If `alpha` or `beta` has no positive entry, `cut_violation` and
#'   `lp_l_inf_error` are `Inf` and `p_hat` and `q_x0` are `NULL`. If the
#'   transport LP fails, `lp_l_inf_error` is `Inf` and `p_hat` and `q_x0` are
#'   `NULL`.
#' @seealso [uc_membership_check()], which returns this verification for
#'   its witness.
#' @examples
#' p <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
#' v <- uc_verify_witness(p, alpha = c(0.5, 0, 0, 0.5), beta = c(0, 0.9, 0.1, 0))
#' v$cut_violation
#' v$lp_l_inf_error
#' @export
uc_verify_witness <- function(p, alpha, beta, cut_rows = NULL) {
  if (!requireNamespace("lpSolve", quietly = TRUE)) {
    stop("Package 'lpSolve' is required for transport LP verification.")
  }
  p <- .uc_validate_p(p)
  cuts <- uc_build_cuts()
  cut_rows <- if (is.null(cut_rows)) seq_len(nrow(cuts$P)) else .uc_validate_cut_rows(cut_rows, nrow(cuts$P))
  alpha <- pmax(0, as.numeric(alpha))
  beta <- pmax(0, as.numeric(beta))
  if (sum(alpha) <= 0 || sum(beta) <= 0) {
    return(list(cut_violation = Inf, lp_l_inf_error = Inf, p_hat = NULL, q_x0 = NULL))
  }
  alpha <- alpha / sum(alpha)
  beta <- beta / sum(beta)
  M_vec <- as.numeric(outer(alpha, beta))
  cut_viol <- max(as.numeric(cuts$M[cut_rows, , drop = FALSE] %*% M_vec) -
                    as.numeric(cuts$P[cut_rows, , drop = FALSE] %*% p))

  # Solve exact transport LP: find w0[1..16] in [0, M_vec] and w1 = M_vec - w0
  # minimizing slack delta s.t. |T_0 w0 - p(0,.,.)| <= delta and |T_1 (M - w0) - p(1,.,.)| <= delta
  rf <- .uc_rf_pairs()
  A_eq <- matrix(0, nrow = 8, ncol = 16)
  rhs_eq <- numeric(8)
  for (iz in 1:4) for (iy in 1:4) {
    col <- iz + 4L * (iy - 1L)
    r0 <- uc_idx(0L, rf$b0[iy], rf$b0[iz])
    r1 <- uc_idx(1L, rf$b1[iy], rf$b1[iz])
    A_eq[r0, col] <- 1
    A_eq[r1, col] <- -1
  }
  for (y in 0:1) for (z in 0:1) {
    rhs_eq[uc_idx(0L, y, z)] <- p[uc_idx(0L, y, z)]
    # sum_{rz,ry -> (y,z) at x=1} (M - w0) = p(1,y,z)  <=>  sum (-w0) = p(1,y,z) - sum M
    mask1 <- rep(0, 16)
    for (iz in 1:4) for (iy in 1:4) {
      if (rf$b1[iy] == y && rf$b1[iz] == z) mask1[iz + 4L * (iy - 1L)] <- 1
    }
    rhs_eq[uc_idx(1L, y, z)] <- p[uc_idx(1L, y, z)] - sum(M_vec * mask1)
  }

  # Vars: w0[1..16] >= 0, delta >= 0
  # Constraints: w0 <= M_vec, A_eq w0 - delta <= rhs_eq, -A_eq w0 - delta <= -rhs_eq
  con <- rbind(
    cbind(diag(16), 0),
    cbind(A_eq, -1),
    cbind(-A_eq, -1)
  )
  dir <- rep("<=", 16 + 8 + 8)
  rhs <- c(M_vec, rhs_eq, -rhs_eq)
  for (sc in c(4L, 0L, 196L)) {
    sol <- lpSolve::lp("min", c(rep(0, 16), 1), con, dir, rhs, scale = sc, timeout = 2L)
    if (sol$status == 0L) break
  }
  if (sol$status != 0L) {
    return(list(cut_violation = cut_viol, lp_l_inf_error = Inf, p_hat = NULL, q_x0 = NULL))
  }
  w0 <- pmin(M_vec, pmax(0, sol$solution[1:16]))
  w1 <- pmax(0, M_vec - w0)
  p_hat <- numeric(8)
  for (iz in 1:4) for (iy in 1:4) {
    col <- iz + 4L * (iy - 1L)
    p_hat[uc_idx(0L, rf$b0[iy], rf$b0[iz])] <- p_hat[uc_idx(0L, rf$b0[iy], rf$b0[iz])] + w0[col]
    p_hat[uc_idx(1L, rf$b1[iy], rf$b1[iz])] <- p_hat[uc_idx(1L, rf$b1[iy], rf$b1[iz])] + w1[col]
  }
  list(
    cut_violation = cut_viol,
    lp_l_inf_error = max(abs(p_hat - p)),
    p_hat = p_hat,
    q_x0 = ifelse(M_vec > 0, w0 / M_vec, 0.5)
  )
}

# Witness check for a candidate: transport residual (full) or total cut violation (relaxation).
.uc_accept <- function(prob, alpha, beta) .uc_candidate_resid(prob, alpha, beta)

# Heuristic witness search over the Evans box (warm start for uc_certify).
# delta = NULL searches (b0, b1, a0, a1); otherwise b1 = b0 - delta and (b0, a0, a1).
.uc_search_witness <- function(p, rows, prob, n_restarts = 25L, seed = 42L, delta = NULL,
                               tol_member = 1e-10, remaining = function() Inf) {
  ev <- uc_evans_bounds(if (is.null(prob$p_exact)) p else prob$p_exact)
  if (!ev$ok) return(list(found = FALSE, merit = -Inf))
  cuts <- uc_build_cuts()
  e0 <- ev$x0; e1 <- ev$x1
  if (!is.null(delta)) {
    b0_min <- max(e0$b_lo, e1$b_lo + delta); b0_max <- min(e0$b_hi, e1$b_hi + delta)
  }
  a_range <- function(e, b) {
    lo <- max(if (b > 1e-12) e$p00 / b else 0, if (1 - b > 1e-12) e$p10 / (1 - b) else 0)
    hi <- min(if (b > 1e-12) 1 - e$p01 / b else 1, if (1 - b > 1e-12) 1 - e$p11 / (1 - b) else 1)
    c(lo, hi)
  }
  # Continuous merit: width of the feasible t-interval (>= 0 when feasible); negative
  # gap widths when the a-range is empty or alpha/beta leave the simplex.
  eval_u <- function(u) {
    u <- pmin(1, pmax(0, u))
    if (is.null(delta)) {
      b0 <- e0$b_lo + u[1] * (e0$b_hi - e0$b_lo); b1 <- e1$b_lo + u[2] * (e1$b_hi - e1$b_lo); ua <- u[3:4]
    } else {
      b0 <- b0_min + u[1] * max(0, b0_max - b0_min); b1 <- min(1, max(0, b0 - delta)); ua <- u[2:3]
    }
    r0 <- a_range(e0, b0); r1 <- a_range(e1, b1)
    if (r0[1] > r0[2] || r1[1] > r1[2]) return(list(merit = min(r0[2] - r0[1], r1[2] - r1[1])))
    a0 <- r0[1] + ua[1] * (r0[2] - r0[1]); a1 <- r1[1] + ua[2] * (r1[2] - r1[1])
    r <- .uc_exact_st_check_impl(p, a0, a1, b0, b1, cut_rows = rows, tol = 1e-12, cuts = cuts)
    if (!r$ok || is.na(r$s) || is.na(r$t)) return(list(merit = r$margin, ab = c(a0, a1, b0, b1)))
    alpha <- c(r$s, a1 - r$s, a0 - r$s, 1 - a0 - a1 + r$s)
    beta <- c(r$t, b1 - r$t, b0 - r$t, 1 - b0 - b1 + r$t)
    mn <- min(alpha, beta)
    list(merit = if (mn < -1e-10) mn else max(0, r$margin), alpha = alpha, beta = beta, ab = c(a0, a1, b0, b1))
  }
  best <- list(merit = -Inf)
  try_u <- function(u) {
    if (remaining() <= 0) return(FALSE)
    res <- eval_u(u)
    if (res$merit > best$merit) best <<- res
    if (is.null(res$alpha)) return(FALSE)
    c0 <- .uc_accept(prob, res$alpha, res$beta)
    if (!is.null(delta) && abs((c0$beta[3] - c0$beta[2]) - delta) > tol_member) return(FALSE)
    if (c0$resid <= tol_member) { best <<- c(res, list(found = TRUE, cand = c0)); return(TRUE) }
    FALSE
  }
  dims <- if (is.null(delta)) 4L else 3L
  if (!is.null(delta) && b0_min > b0_max + 1e-12) return(list(found = FALSE, merit = b0_max - b0_min))
  starts <- as.matrix(expand.grid(rep(list(c(0, 0.5, 1)), dims)))    # all faces of the search box
  for (i in seq_len(nrow(starts))) {
    if (remaining() <= 0) break
    if (try_u(starts[i, ])) return(best)
  }
  if (n_restarts > 0L) {
    if (!is.null(seed)) set.seed(seed)
    for (rr in seq_len(n_restarts)) {
      if (remaining() <= 0) break
      fit <- optim(runif(dims), function(u) {
        if (remaining() <= 0) return(1e6)
        -eval_u(u)$merit + 10 * sum(pmax(0, -u) + pmax(0, u - 1))
      },
                   method = "Nelder-Mead", control = list(maxit = 200))
      if (try_u(fit$par)) return(best)
    }
  }
  # Polish the best endpoint with alternating exact LPs (full mode, no ATE constraint).
  if (!is.null(best$ab) && prob$mode == "full" && is.null(delta) && remaining() > 0) {
    ab <- best$ab
    s0 <- 0.5 * (max(0, ab[1] + ab[2] - 1) + min(ab[1], ab[2]))
    t0 <- 0.5 * (max(0, ab[3] + ab[4] - 1) + min(ab[3], ab[4]))
    al <- c(s0, ab[2] - s0, ab[1] - s0, 1 - ab[1] - ab[2] + s0)
    be <- c(t0, ab[4] - t0, ab[3] - t0, 1 - ab[3] - ab[4] + t0)
    c0 <- .uc_polish(prob, al, be, tol = tol_member, remaining = remaining)
    if (c0$resid <= tol_member) return(c(best, list(found = TRUE, cand = c0)))
  }
  c(best, list(found = FALSE))
}
