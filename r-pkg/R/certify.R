# ==============================================================================
# Certified decision procedure: spatial branch-and-bound over (alpha, beta)
#
# Node LP over a box B = [aL, aU] x [bL, bU]: McCormick envelopes relax
# M = alpha (x) beta; the transport constraints (full mode) or a subset of the
# 204 cuts (relaxation mode) are kept exactly; slack variables measure the
# residual. A box whose minimal residual is positive contains no realization,
# so the smallest residual over the discarded boxes is a lower bound on the L1
# distance from p to the model (or the total cut violation of the relaxation).
#
# Exact mode prunes only on bounds evaluated in rational arithmetic (gmp): the
# Lagrangian bound from the LP duals (Neumaier & Shcherbina 2004), with an exact
# rational re-solve (rcdd::lpcdd) as fallback. A double-precision p is first
# renormalized exactly, so the certificate is for that rational distribution.
# ==============================================================================

.uc_vM <- function(i, j) 8L + i + 4L * (j - 1L)        # M[i, j] = vec(outer(alpha, beta))

# lp_solve can cycle on degenerate LPs: bound each call and retry with other scalings.
# Geometric scaling (4) first: the default (196) can return "optimal" points that violate
# constraints by ~1e-7 in the original units.
.uc_lp <- function(cvec, A, dir, rhs, sens = FALSE, timeout = 2L) {
  for (sc in c(4L, 0L, 196L)) {
    sol <- lpSolve::lp("min", cvec, A, dir, rhs, compute.sens = sens, scale = sc, timeout = timeout)
    if (sol$status %in% c(0L, 2L)) return(sol)
  }
  sol
}

# Box-independent part of the node LP.
.uc_bnb_problem <- function(p, mode = c("full", "relaxation"), cut_rows = NULL, ate_range = NULL,
                            p_exact = NULL) {
  mode <- match.arg(mode)
  rf <- .uc_rf_pairs()
  if (mode == "full") {
    nslack <- 16L                                      # e+ (8), e- (8)
    nv0 <- 40L                                         # alpha, beta, M, w0
  } else {
    if (is.null(cut_rows)) stop("relaxation mode needs cut_rows")
    cuts <- uc_build_cuts()
    cut_rows <- .uc_validate_cut_rows(cut_rows, nrow(cuts$P))
    nslack <- length(cut_rows)                         # one violation slack per cut
    nv0 <- 24L                                         # alpha, beta, M
  }
  nate <- if (is.null(ate_range)) 0L else 2L          # soft ATE-range slacks
  nv <- nv0 + nslack + nate
  # sum alpha = 1, sum beta = 1, row and column sums of M
  Aeq <- matrix(0, 10L, nv); beq <- numeric(10L)
  Aeq[1, 1:4] <- 1; beq[1] <- 1
  Aeq[2, 5:8] <- 1; beq[2] <- 1
  for (i in 1:4) { Aeq[2 + i, .uc_vM(i, 1:4)] <- 1; Aeq[2 + i, i] <- -1 }
  for (j in 1:4) { Aeq[6 + j, .uc_vM(1:4, j)] <- 1; Aeq[6 + j, 4 + j] <- -1 }
  beq_cells <- integer(0)
  if (mode == "full") {
    vW <- function(i, j) 24L + i + 4L * (j - 1L)
    Ac <- matrix(0, 8L, nv)
    for (x in 0:1) for (y in 0:1) for (z in 0:1) {
      c0 <- uc_idx(x, y, z)
      for (i in 1:4) for (j in 1:4) {
        zi <- if (x == 0L) rf$b0[i] else rf$b1[i]
        yj <- if (x == 0L) rf$b0[j] else rf$b1[j]
        if (zi == z && yj == y) {
          if (x == 0L) {
            Ac[c0, vW(i, j)] <- Ac[c0, vW(i, j)] + 1
          } else {
            Ac[c0, .uc_vM(i, j)] <- Ac[c0, .uc_vM(i, j)] + 1
            Ac[c0, vW(i, j)] <- Ac[c0, vW(i, j)] - 1
          }
        }
      }
      Ac[c0, 40L + c0] <- 1; Ac[c0, 48L + c0] <- -1
    }
    Aeq <- rbind(Aeq, Ac); beq <- c(beq, p); beq_cells <- 11:18
    G0 <- matrix(0, 16L, nv)                          # w0 <= M
    for (i in 1:4) for (j in 1:4) {
      k <- i + 4L * (j - 1L); G0[k, vW(i, j)] <- 1; G0[k, .uc_vM(i, j)] <- -1
    }
    h0 <- numeric(16L); h0_p <- NULL
  } else {
    G0 <- matrix(0, nslack, nv)                       # M_k . vec(M) - e_k <= P_k . p
    G0[, 9:24] <- cuts$M[cut_rows, , drop = FALSE]
    G0[cbind(seq_len(nslack), 24L + seq_len(nslack))] <- -1
    h0_p <- cuts$P[cut_rows, , drop = FALSE]
    h0 <- as.numeric(h0_p %*% p)
  }
  if (nate > 0L) {                                     # lo - s_lo <= beta3 - beta2 <= hi + s_hi
    if (length(ate_range) != 2L || any(!is.finite(ate_range)) || ate_range[1] > ate_range[2]) {
      stop("ate_range must be a finite length-2 vector c(lo, hi) with lo <= hi.")
    }
    Ga <- matrix(0, 2L, nv)
    Ga[1, 6] <- 1; Ga[1, 7] <- -1; Ga[1, nv0 + nslack + 1L] <- -1
    Ga[2, 6] <- -1; Ga[2, 7] <- 1; Ga[2, nv0 + nslack + 2L] <- -1
    G0 <- rbind(G0, Ga); h0 <- c(h0, as.numeric(ate_range) * c(-1, 1))
  }
  up <- rep(1, nv); if (nate > 0L) up[nv0 + nslack + 1:2] <- max(2, 1 + max(abs(as.numeric(ate_range))))
  list(p = p, p_exact = p_exact, mode = mode, cut_rows = cut_rows, ate_range = ate_range,
       nv = nv, nv0 = nv0, nslack = nslack, nate = nate,
       cvec = c(rep(0, nv0), rep(1, nslack + nate)), up = up,
       Aeq = Aeq, beq = beq, beq_cells = beq_cells, G0 = G0, h0 = h0, h0_p = h0_p)
}

# Box-dependent rows: McCormick envelopes (64) and box bounds on alpha, beta (16).
.uc_box_rows <- function(prob, box) {
  G <- matrix(0, 80L, prob$nv); h <- numeric(80L); r <- 0L
  aL <- box$aL; aU <- box$aU; bL <- box$bL; bU <- box$bU
  for (i in 1:4) for (j in 1:4) {
    m <- .uc_vM(i, j); b <- 4L + j
    r <- r + 1L; G[r, m] <- -1; G[r, i] <- bL[j]; G[r, b] <- aL[i]; h[r] <- aL[i] * bL[j]
    r <- r + 1L; G[r, m] <- -1; G[r, i] <- bU[j]; G[r, b] <- aU[i]; h[r] <- aU[i] * bU[j]
    r <- r + 1L; G[r, m] <- 1; G[r, i] <- -bL[j]; G[r, b] <- -aU[i]; h[r] <- -aU[i] * bL[j]
    r <- r + 1L; G[r, m] <- 1; G[r, i] <- -bU[j]; G[r, b] <- -aL[i]; h[r] <- -aL[i] * bU[j]
  }
  for (i in 1:4) {
    r <- r + 1L; G[r, i] <- -1; h[r] <- -aL[i]
    r <- r + 1L; G[r, i] <- 1; h[r] <- aU[i]
  }
  for (j in 1:4) {
    r <- r + 1L; G[r, 4L + j] <- -1; h[r] <- -bL[j]
    r <- r + 1L; G[r, 4L + j] <- 1; h[r] <- bU[j]
  }
  list(G = G, h = h)
}

# Solve the node LP; `extra` adds rows (list(G, h)) and optionally replaces the objective.
.uc_node_lp <- function(prob, box, sens = FALSE, extra = NULL) {
  br <- .uc_box_rows(prob, box)
  G <- rbind(prob$G0, br$G); h <- c(prob$h0, br$h)
  cvec <- prob$cvec
  if (!is.null(extra)) {
    if (!is.null(extra$G)) { G <- rbind(G, extra$G); h <- c(h, extra$h) }
    if (!is.null(extra$cvec)) cvec <- extra$cvec
  }
  neq <- nrow(prob$Aeq)
  sol <- .uc_lp(cvec, rbind(prob$Aeq, G), c(rep("=", neq), rep("<=", nrow(G))), c(prob$beq, h), sens = sens)
  list(status = sol$status, obj = sol$objval, x = sol$solution,
       duals = if (sens) sol$duals else NULL, G = G, h = h)
}

.uc_full_box <- function() list(aL = rep(0, 4), aU = rep(1, 4), bL = rep(0, 4), bU = rep(1, 4))

.uc_box_ok <- function(box, tol = 1e-12) {
  sum(box$aL) <= 1 + tol && sum(box$aU) >= 1 - tol && sum(box$bL) <= 1 + tol && sum(box$bU) >= 1 - tol
}

# Residual of a candidate (alpha, beta), computed a posteriori so that an inaccurate LP can
# only overstate it: full mode, the L1 distance from p to the distribution of an explicit
# transport plan for alpha (x) beta; relaxation mode, the total violation of the cuts.
.uc_candidate_resid <- function(prob, alpha, beta) {
  alpha <- pmax(0, as.numeric(alpha))
  beta <- pmax(0, as.numeric(beta))
  if (sum(alpha) <= 0 || sum(beta) <= 0) {
    return(list(resid = Inf, alpha = alpha, beta = beta))
  }
  alpha <- alpha / sum(alpha)
  beta <- beta / sum(beta)
  if (prob$mode == "full") {
    v <- uc_verify_witness(prob$p, alpha, beta)
    resid <- if (is.null(v$p_hat)) Inf else sum(abs(v$p_hat - prob$p))
  } else {
    rows <- prob$cut_rows
    lhs <- as.numeric(uc_build_cuts()$M[rows, , drop = FALSE] %*% as.numeric(outer(alpha, beta)))
    resid <- sum(pmax(0, lhs - prob$h0[seq_along(rows)]))
  }
  list(resid = resid, alpha = alpha, beta = beta,
       verification = if (prob$mode == "full") v else NULL)
}

# Alternating exact LPs: fix beta and choose the best alpha, then fix alpha and choose beta.
.uc_polish <- function(prob, alpha, beta, iters = 8L, tol = 1e-10, remaining = function() Inf) {
  best <- .uc_candidate_resid(prob, alpha, beta)
  for (it in seq_len(iters)) {
    if (best$resid <= tol || remaining() <= 0) break
    b1 <- .uc_full_box(); b1$bL <- b1$bU <- best$beta
    r1 <- .uc_node_lp(prob, b1)
    if (r1$status == 0L) {
      c1 <- .uc_candidate_resid(prob, r1$x[1:4], best$beta)
      if (c1$resid < best$resid) best <- c1
    }
    if (remaining() <= 0) break
    b2 <- .uc_full_box(); b2$aL <- b2$aU <- best$alpha
    r2 <- .uc_node_lp(prob, b2)
    if (r2$status == 0L) {
      c2 <- .uc_candidate_resid(prob, best$alpha, r2$x[5:8])
      if (c2$resid < best$resid) best <- c2
    }
  }
  best
}

# Node-LP data in exact rationals.
.uc_exact_rows <- function(prob, box) {
  q <- gmp::as.bigq
  beq <- q(prob$beq)
  if (length(prob$beq_cells)) beq[prob$beq_cells] <- prob$p_exact
  h0 <- q(prob$h0)
  if (prob$mode == "relaxation") {
    h0[seq_len(prob$nslack)] <- gmp::`%*%`(q(prob$h0_p), prob$p_exact)
  }
  if (prob$nate > 0L) {
    na <- length(prob$h0)
    h0[na - 1L] <- -prob$ate_range_q[1]; h0[na] <- prob$ate_range_q[2]
  }
  aL <- q(box$aL); aU <- q(box$aU); bL <- q(box$bL); bU <- q(box$bU)
  hb <- q(numeric(80L)); r <- 0L
  for (i in 1:4) for (j in 1:4) {
    hb[r + 1L] <- aL[i] * bL[j]; hb[r + 2L] <- aU[i] * bU[j]
    hb[r + 3L] <- -aU[i] * bL[j]; hb[r + 4L] <- -aL[i] * bU[j]; r <- r + 4L
  }
  hb[65:72] <- c(rbind(-aL, aU)); hb[73:80] <- c(rbind(-bL, bU))
  br <- .uc_box_rows(prob, box)                       # coefficients are box bounds (exact doubles)
  lo <- q(numeric(prob$nv)); up <- q(prob$up)
  if (prob$nate > 0L) {
    up[prob$nv - 1:0] <- 1 + max(abs(prob$ate_range_q))
  }
  lo[1:4] <- aL; up[1:4] <- aU; lo[5:8] <- bL; up[5:8] <- bU
  list(Aeq = q(prob$Aeq), beq = beq, G = q(rbind(prob$G0, br$G)), h = c(h0, hb), lo = lo, up = up)
}

# Rational lower bound on the node LP optimum from (possibly inexact) duals. Valid for
# any duals: c'v >= b'y - h'z + sum_j min(d_j lo_j, d_j up_j), d = c - Aeq'y + G'z, z >= 0.
.uc_safe_bound <- function(prob, box, duals) {
  neq <- nrow(prob$Aeq)
  ng <- nrow(prob$G0) + 80L
  if (!.uc_plain(duals, na = TRUE) || length(duals) < neq + ng ||
      any(!is.finite(duals[seq_len(neq + ng)]))) {
    return(gmp::as.bigq(0))
  }
  y <- gmp::as.bigq(duals[seq_len(neq)])
  z <- gmp::as.bigq(pmax(0, -duals[neq + seq_len(ng)]))
  ex <- .uc_exact_rows(prob, box)
  d <- gmp::as.bigq(prob$cvec) - gmp::`%*%`(t(ex$Aeq), y) + gmp::`%*%`(t(ex$G), z)
  dl <- d * ex$lo; du <- d * ex$up
  m <- dl; sel <- du < dl; m[sel] <- du[sel]
  sum(m) + sum(ex$beq * y) - sum(ex$h * z)
}

# Fallback: solve the node LP exactly in rationals with rcdd::lpcdd.
# Returns an exact bigq optimum when Optimal, Inf when Inconsistent / StrucInconsistent
# (so empty boxes do not fabricate a finite distance_lb), and bigq(0) otherwise.
.uc_lpcdd_bound <- function(prob, box) {
  ex <- .uc_exact_rows(prob, box)
  nv <- prob$nv
  I <- gmp::as.bigq(diag(nv))
  a1 <- rbind(ex$G, -I, I); b1 <- c(ex$h, -ex$lo, ex$up)
  h <- rcdd::makeH(matrix(as.character(a1), nrow(a1)), as.character(b1),
                   matrix(as.character(ex$Aeq), nrow(ex$Aeq)), as.character(ex$beq))
  out <- rcdd::lpcdd(h, as.character(gmp::as.bigq(prob$cvec)), minimize = TRUE)
  if (out$solution.type == "Optimal") return(gmp::as.bigq(out$optimal.value))
  if (out$solution.type %in% c("Inconsistent", "StrucInconsistent")) return(Inf)
  gmp::as.bigq(0)
}

# Pruning bound for a node LP: positive numeric (or Inf if infeasible), or NA_real_
# when the box must be kept and split. In exact mode, an LP status 2 (infeasible) is
# verified in exact rational arithmetic via rcdd::lpcdd before discarding the box.
.uc_prune_bound <- function(prob, box, node, exact = FALSE, tol_prune = 1e-7) {
  if (node$status == 2L) {
    if (!exact) return(list(bound = Inf, fallback = FALSE, lp_failure = FALSE))
    lb2 <- .uc_lpcdd_bound(prob, box)
    if (identical(lb2, Inf)) return(list(bound = Inf, fallback = TRUE, lp_failure = FALSE))
    if (isTRUE(lb2 > 0)) return(list(bound = as.numeric(lb2), fallback = TRUE, lp_failure = FALSE))
    return(list(bound = NA_real_, fallback = TRUE, lp_failure = TRUE))
  }
  if (node$status != 0L) return(list(bound = NA_real_, fallback = FALSE, lp_failure = TRUE))
  if (node$obj <= tol_prune) return(list(bound = NA_real_, fallback = FALSE, lp_failure = FALSE))
  if (!exact) return(list(bound = node$obj, fallback = FALSE, lp_failure = FALSE))
  lb <- .uc_safe_bound(prob, box, node$duals)
  if (isTRUE(lb > 0)) return(list(bound = as.numeric(lb), fallback = FALSE, lp_failure = FALSE))
  lb2 <- .uc_lpcdd_bound(prob, box)
  if (identical(lb2, Inf)) return(list(bound = Inf, fallback = TRUE, lp_failure = FALSE))
  if (isTRUE(lb2 > 0)) return(list(bound = as.numeric(lb2), fallback = TRUE, lp_failure = FALSE))
  list(bound = NA_real_, fallback = TRUE, lp_failure = FALSE)
}

.uc_as_exact_p <- function(p) {
  if (inherits(p, "bigq")) return(p)
  q <- gmp::as.bigq(as.numeric(p))
  q / sum(q)
}

#' Certified membership by spatial branch-and-bound
#'
#' Decides whether `p` is in the UC model (full mode) or satisfies a subset of
#' the cuts (relaxation mode), by branch-and-bound over the response-type
#' distributions \eqn{(\alpha, \beta)}. Returns either a verified witness or a
#' lower bound on the distance from `p` to the model.
#'
#' Each node of the search is a box \eqn{[\alpha_L, \alpha_U] \times
#' [\beta_L, \beta_U]}. On a box, the product \eqn{M = \alpha \beta^\top} is
#' replaced by its McCormick envelope and a linear program minimizes the
#' residual: in full mode the L1 distance between `p` and the distribution of
#' a transport plan for \eqn{M}, in relaxation mode the total violation of the
#' cuts in `cut_rows`. If the minimum exceeds the pruning threshold, the box
#' contains no realization and is discarded; otherwise the LP solution is
#' checked as a candidate and the box is split along the coordinate with the
#' largest McCormick gap. The search visits boxes in order of their bound.
#'
#' **What is certified.**
#' * `status = "member"` (or `"passes"`): an explicit \eqn{(\alpha, \beta)}
#'   (and transport plan) whose residual, recomputed a posteriori in floating
#'   point, is at most `tol_member`. In full mode this means `p` is within L1
#'   distance `tol_member` of a UC distribution. Inaccuracy of the LP can only
#'   make acceptance stricter. Set `require_exact_witness = TRUE` with exact
#'   mode to require rational attainment.
#' * `status = "non_member"` (or `"fails"`): every box was discarded.
#'   `distance_lb` is the smallest bound over the discarded boxes, a lower
#'   bound on the L1 distance from `p` to the model (full mode) or on the total
#'   cut violation (relaxation). With `exact = FALSE` the bounds are
#'   floating-point LP optima, used only when they exceed `tol_prune`
#'   (default `1e-7`), so the result is reliable up to the LP solver's accuracy.
#'   With `exact = TRUE` a box is discarded only when a bound evaluated in
#'   rational arithmetic is positive: a Lagrangian bound from the LP duals
#'   (Neumaier and Shcherbina 2004), or, if that bound is not positive, an
#'   exact rational solve of the node LP with [rcdd::lpcdd()]. The result is
#'   then a proof. A double-precision `p` is first renormalized exactly, so the
#'   proof is for that rational distribution; pass a [gmp::as.bigq()] vector
#'   to certify a given rational `p`.
#' * `status = "unknown"`: the budget (`max_nodes`, `time_limit`) ran out.
#'   This typically happens when the distance from `p` to the model lies
#'   between `tol_member` and `tol_prune`; [uc_membership_check()] then retries
#'   in exact mode with a smaller threshold.
#'
#' With `certificates = TRUE` (and `exact = FALSE`), the closed-form checks
#' [uc_evans_bounds()], [uc_k159_poly_check()],
#' [uc_antidiag_cross_ratio_check()] and [uc_spp_witness_check()] are tried
#' first, when [uc_certificate_allowed()] permits them for the mode. They
#' verify proposed refutations against the rational target.
#'
#' With `ate_range`, only realizations whose ATE \eqn{\beta_3 - \beta_2} lies
#' in \eqn{[lo, hi]} count: the ATE constraint is relaxed with slack variables
#' that are added to the residual, and a witness must satisfy it within
#' `tol_member`. A `"non_member"` result then certifies that no realization has
#' its ATE in the range.
#'
#' @param p Length-8 distribution in canonical order: a numeric vector (for
#'   example from [uc_dist()]), or a [gmp::bigq] vector for an exact rational
#'   distribution.
#' @param mode `"full"` (the UC model, with exact transport constraints) or
#'   `"relaxation"` (only the cuts in `cut_rows`).
#' @param cut_rows Rows of [uc_build_cuts()] for relaxation mode; ignored in
#'   full mode.
#' @param ate_range Optional `c(lo, hi)`: consider only realizations whose
#'   ATE \eqn{P(Y(1) = 1) - P(Y(0) = 1)} lies in \eqn{[lo, hi]}.
#' @param max_nodes Maximum number of boxes to expand before giving up with
#'   status `"unknown"`.
#' @param time_limit Elapsed-time budget in seconds, checked between solver
#'   calls. An individual solver call can finish after the deadline.
#' @param tol_prune A box is discarded only when its LP bound exceeds this
#'   threshold (in exact mode, additionally only when a rational bound is
#'   positive).
#' @param tol_member A candidate is accepted as a witness when its a posteriori
#'   residual is at most this.
#' @param exact If `TRUE`, discard boxes only on bounds verified in exact
#'   rational arithmetic, making `"non_member"` rigorous. Slower. A double `p`
#'   is read as the rational law with exactly its binary64 values, so pass a
#'   [gmp::bigq] vector to give a decimal or rational law exactly. The first
#'   such call in a session warns (condition class `ucbinary_exact_double`);
#'   `options(ucbinary.warn_exact_double = FALSE)` silences the warning.
#' @param certificates If `TRUE`, try the closed-form certificates first.
#'   Exact mode uses the rational branch-and-bound path.
#' @param warm_start Optional list of candidates `list(alpha = , beta = )` to
#'   check before the search.
#' @param verbose If `TRUE`, report progress every 500 nodes.
#' @param return_proof With `exact = TRUE`, return the rational refutation and
#'   its partition for [uc_check_proof()].
#' @param require_exact_witness With `exact = TRUE`, accept a positive result
#'   only after recovering a rational witness for the exact target. Approximate
#'   candidates can guide the search.
#' @return A list with
#'   * `status`: `"member"`, `"non_member"` or `"unknown"` in full mode;
#'     `"passes"`, `"fails"` or `"unknown"` in relaxation mode;
#'   * `certificate`: how the status was obtained: `"witness"`,
#'     `"rational_witness"`, `"bnb"`
#'     (floating-point branch-and-bound), `"bnb_exact"` (exact),
#'     `"evans"`, `"k159"`, `"cross_ratio"`, `"spp_w"` (closed-form checks), or
#'     `NA` when unknown;
#'   * `mode`, `exact`: the arguments;
#'   * `evidence`: the guarantee of the verdict;
#'   * `exact_target`: the rational law used in an exact computation, or `NULL`;
#'   * `proof`: optional replay data for a rational branch-and-bound
#'     refutation. Check it with [uc_check_proof()].
#'   * `distance_lb`: for a branch-and-bound non-member, the lower bound on
#'     the residual described above; otherwise `NA`;
#'   * `witness`: for a member, a list with `alpha`, `beta`, `residual` and
#'     `ate`; otherwise `NULL`;
#'   * `budget`: a list with `nodes` (boxes expanded), `lps` (LPs solved),
#'     `seconds`, `open_nodes` and `min_open_bound` (when stopped early),
#'     `exact_fallbacks` (exact rational re-solves) and `lp_failures`.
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
#' @seealso [uc_membership_check()] (recommended entry point, adds a fast
#'   heuristic witness search and escalation), [uc_ate_gap_certify()]
#' @examples
#' # Midpoint of two UC distributions: not in the model (non-convexity),
#' # refuted by branch-and-bound alone
#' p_mid <- 0.5 * uc_dist(0, 0, 1/4, 1/4, 1/4, 1/4, 0, 0) +
#'   0.5 * uc_dist(0, 0, 9/16, 3/16, 1/16, 3/16, 0, 0)
#' r <- uc_certify(p_mid, certificates = FALSE)
#' r$status
#' r$distance_lb
#'
#' # An exact rational certificate
#' q <- gmp::as.bigq(c("0", "0", "2/5", "1/20", "1/20", "1/2", "0", "0"))
#' uc_certify(q, exact = TRUE)[c("status", "certificate", "distance_lb")]
#' @export
uc_certify <- function(p, mode = c("full", "relaxation"), cut_rows = NULL, ate_range = NULL,
                       max_nodes = 20000L, time_limit = Inf, tol_prune = 1e-7, tol_member = 1e-10,
                       exact = FALSE, certificates = TRUE, warm_start = NULL, verbose = FALSE,
                       return_proof = FALSE, require_exact_witness = FALSE) {
  leave <- .uc_enter(p, exact)
  on.exit(leave(), add = TRUE)
  mode <- match.arg(mode)
  t_start <- proc.time()[["elapsed"]]
  remaining <- .uc_deadline(time_limit)
  max_nodes <- .uc_nonnegative_scalar(max_nodes, "max_nodes", allow_inf = TRUE, whole = TRUE)
  tol_prune <- .uc_nonnegative_scalar(tol_prune, "tol_prune")
  tol_member <- .uc_nonnegative_scalar(tol_member, "tol_member")
  if ((return_proof || require_exact_witness) && !exact) stop("This option requires exact = TRUE.")
  p_in <- p
  p <- .uc_validate_p(p)
  p_exact <- if (inherits(p_in, "bigq")) p_in else if (exact) .uc_as_exact_p(p) else NULL
  if (mode == "full") {
    cut_rows <- NULL
  } else {
    cut_rows <- .uc_validate_cut_rows(cut_rows)
  }
  ok_lab <- if (mode == "full") "member" else "passes"
  no_lab <- if (mode == "full") "non_member" else "fails"
  lps <- 0L; fallbacks <- 0L; lp_failures <- 0L
  tree <- list()
  done <- function(status, certificate, distance_lb = NA_real_, witness = NULL, nodes = 0L,
                   open = 0L, min_open = NA_real_) {
    proof <- if (return_proof && identical(certificate, "bnb_exact")) {
      list(version = 1L, mode = mode, p = p_exact, ate_range = prob$ate_range_q,
           cut_ids = if (mode == "relaxation") uc_build_cuts()$id[cut_rows] else NULL, tree = tree)
    } else NULL
    list(status = status, certificate = certificate, mode = mode, exact = exact,
         evidence = .uc_evidence(status, certificate),
         exact_target = p_exact, distance_lb = distance_lb, witness = witness, proof = proof,
         budget = list(nodes = nodes, lps = lps, seconds = proc.time()[["elapsed"]] - t_start,
                       open_nodes = open, min_open_bound = min_open,
                       exact_fallbacks = fallbacks, lp_failures = lp_failures))
  }
  if (certificates && !exact) {
    rows_chk <- if (mode == "full") NULL else cut_rows
    fc <- .uc_fast_certificates(p_in, mode, rows_chk)
    if (!is.null(fc)) {
      p_exact <- .uc_as_exact_p(if (inherits(p_in, "bigq")) p_in else p)
      return(done(no_lab, fc$certificate))
    }
  }
  prob <- .uc_bnb_problem(p, mode, cut_rows, ate_range, p_exact)
  if (!is.null(ate_range) && exact) {
    prob$ate_range_q <- if (inherits(ate_range, "bigq")) ate_range else gmp::as.bigq(as.numeric(ate_range))
  }
  ate_ok <- function(beta) {
    if (is.null(ate_range)) return(TRUE)
    a <- beta[3] - beta[2]
    a >= ate_range[1] - tol_member && a <= ate_range[2] + tol_member
  }
  witness_of <- function(c0) {
    if (c0$resid > tol_member || !ate_ok(c0$beta)) return(NULL)
    if (require_exact_witness) {
      return(.uc_exact_candidate(prob, c0$alpha, c0$beta, ate_range = prob$ate_range_q))
    }
    list(alpha = c0$alpha, beta = c0$beta, residual = c0$resid,
         ate = c0$beta[3] - c0$beta[2], verification = c0$verification)
  }
  witness_label <- if (require_exact_witness) "rational_witness" else "witness"
  for (ws in warm_start) {
    if (remaining() <= 0) break
    if (require_exact_witness) {
      w <- .uc_exact_candidate(prob, ws$alpha, ws$beta, ate_range = prob$ate_range_q)
      if (!is.null(w)) return(done(ok_lab, witness_label, witness = w))
    }
    c0 <- .uc_candidate_resid(prob, ws$alpha, ws$beta); lps <- lps + 1L
    w <- witness_of(c0)
    if (!is.null(w)) return(done(ok_lab, witness_label, witness = w))
  }
  # Bound used to discard a box (Inf if infeasible), or NA when the box must be kept.
  prune_bound <- function(box, node, id) {
    res <- .uc_prune_bound(prob, box, node, exact = exact, tol_prune = tol_prune)
    if (res$fallback) fallbacks <<- fallbacks + 1L
    if (res$lp_failure) lp_failures <<- lp_failures + 1L
    if (return_proof && !is.na(res$bound)) {
      tree[[id]] <<- if (res$fallback) list(type = "lp") else list(type = "dual", duals = node$duals)
    }
    res$bound
  }
  if (remaining() <= 0) return(done("unknown", NA_character_, open = 1L))
  root <- .uc_full_box()
  node <- .uc_node_lp(prob, root, sens = exact); lps <- lps + 1L
  lb <- prune_bound(root, node, 1L)
  if (!is.na(lb)) return(done(no_lab, if (exact) "bnb_exact" else "bnb", distance_lb = lb))
  boxes <- list(root); xs <- list(if (node$status == 0L) node$x else NULL)
  bnd <- if (node$status == 0L) node$obj else 0; alive <- TRUE
  proof_ids <- 1L
  distance_lb <- Inf; nodes <- 0L
  repeat {
    live <- which(alive)
    if (!length(live)) break
    k <- live[which.min(bnd[live])]
    alive[k] <- FALSE
    nodes <- nodes + 1L
    if (nodes > max_nodes || remaining() <= 0) {
      return(done("unknown", NA_character_, nodes = nodes - 1L, open = length(live), min_open = bnd[k]))
    }
    box <- boxes[[k]]; x <- xs[[k]]
    if (!is.null(x)) {
      alpha <- x[1:4]; beta <- x[5:8]
      c0 <- .uc_candidate_resid(prob, alpha, beta); lps <- lps + 1L
      if (c0$resid > tol_member && bnd[k] < 1e-6 && nodes %% 25L == 1L) {
        c0 <- .uc_polish(prob, alpha, beta, tol = tol_member, remaining = remaining); lps <- lps + 17L
      }
      w0 <- witness_of(c0)
      if (!is.null(w0)) {
        return(done(ok_lab, witness_label, witness = w0, nodes = nodes, open = length(live) - 1L))
      }
      gap <- abs(matrix(x[9:24], 4, 4) - outer(alpha, beta))
      ij <- arrayInd(which.max(gap), dim(gap)); i <- ij[1]; j <- ij[2]
      split_a <- (box$aU[i] - box$aL[i]) >= (box$bU[j] - box$bL[j])
      if (max(gap) < 1e-12) {                          # relaxation tight: split the widest interval
        w <- c(box$aU - box$aL, box$bU - box$bL); wi <- which.max(w)
        split_a <- wi <= 4L; i <- if (split_a) wi else 1L; j <- if (split_a) 1L else wi - 4L
      }
    } else {                                           # LP failed at this node: split the widest interval
      w <- c(box$aU - box$aL, box$bU - box$bL); wi <- which.max(w)
      split_a <- wi <= 4L; i <- if (split_a) wi else 1L; j <- if (split_a) 1L else wi - 4L
    }
    coordinate <- if (split_a) i else j + 4L
    children <- .uc_split_box(box, coordinate)
    if (return_proof) {
      id <- proof_ids[k]
      ids <- max(id, length(tree)) + 1:2
      length(tree) <- ids[2L]
      tree[[id]] <- list(type = "split", coordinate = coordinate, children = ids)
    }
    for (side in 1:2) {
      if (remaining() <= 0) {
        return(done("unknown", NA_character_, nodes = nodes, open = sum(alive) + 3L - side))
      }
      nb <- children[[side]]
      id <- if (return_proof) ids[side] else 0L
      if (!.uc_box_ok(nb) && (!exact || !.uc_box_ok_exact(nb))) {
        if (return_proof) tree[[id]] <- list(type = "simplex")
        next
      }
      nd <- .uc_node_lp(prob, nb, sens = exact); lps <- lps + 1L
      lb <- prune_bound(nb, nd, id)
      if (!is.na(lb)) { distance_lb <- min(distance_lb, lb); next }
      boxes[[length(boxes) + 1L]] <- nb
      xs[[length(xs) + 1L]] <- if (nd$status == 0L) nd$x else NULL
      bnd <- c(bnd, if (nd$status == 0L) nd$obj else bnd[k]); alive <- c(alive, TRUE)
      if (return_proof) proof_ids <- c(proof_ids, id)
    }
    if (verbose && nodes %% 500L == 0L) {
      message(sprintf("uc_certify: %d nodes, %d open, bound %.3g", nodes, sum(alive), bnd[k]))
    }
  }
  done(no_lab, if (exact) "bnb_exact" else "bnb", distance_lb = distance_lb, nodes = nodes)
}
