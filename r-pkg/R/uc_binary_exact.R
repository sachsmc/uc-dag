# ==============================================================================
# uc_binary_exact.R — Exact Binary (2 x 2 x 2) Unrelated Confounding (UC) Solver
#
# Standalone R module implementing the exact polyhedral, bilinear, and
# algebraic characterization of the binary (X, Y, Z) in {0,1}^3 marginal model
# under the Unrelated Confounding DAG (Evans 2012, Figure 3):
#   U1 -> X, U1 -> Z, U2 -> X, U2 -> Y, X -> Z, X -> Y, with U1 _||_ U2.
#
# Formally verified counterparts live in Lean 4 under ../lean/UCConstraints/:
#   - BilinearReduction.lean     : inUCModel_iff_inUCBilinear
#   - BinaryCuts.lean            : transport_exists_iff_cuts, binary_UC_iff_cuts
#   - BinaryCube.lean            : Evans 4.2 equivalence, Orbit 24, cross-ratio,
#                                  incompleteness, non-convexity
#   - BinaryCubeAlgebraic.lean   : (a0, a1, b0, b1, s, t) reparameterization,
#                                  Orbit-7 decoupling, uc_k159_poly, uc_d175_cuts
#   - BinaryCubeElimination.lean : Fourier-Motzkin elimination &
#                                  binary_UC_iff_5d_t_eliminated
#
# Dependencies: rcdd, lpSolve (CRAN)
# ==============================================================================

.uc_env <- new.env(parent = emptyenv())

#' Index into canonical 8-vector for (x, y, z) in {0, 1}^3
#' Ordering: 1 + x + 2*y + 4*z (p000, p100, p010, p110, p001, p101, p011, p111)
uc_idx <- function(x, y, z) {
  1L + as.integer(x) + 2L * as.integer(y) + 4L * as.integer(z)
}

#' Construct and validate a binary cube distribution vector
uc_dist <- function(p000, p100, p010, p110, p001, p101, p011, p111, tol = 1e-10) {
  p <- as.numeric(c(p000, p100, p010, p110, p001, p101, p011, p111))
  names(p) <- c("p000", "p100", "p010", "p110", "p001", "p101", "p011", "p111")
  if (any(!is.finite(p)) || any(p < -tol) || abs(sum(p) - 1) > tol) {
    stop("Invalid probability distribution: entries must be >= 0 and sum to 1.")
  }
  p <- pmax(0, p)
  p / sum(p)
}

#' Convert a 2x2x2 array p[x+1, y+1, z+1] to canonical 8-vector
uc_dist_from_array <- function(arr, tol = 1e-10) {
  if (!identical(dim(arr), c(2L, 2L, 2L))) {
    stop("Expected a 2 x 2 x 2 array indexed by [x+1, y+1, z+1].")
  }
  uc_dist(
    arr[1, 1, 1], arr[2, 1, 1], arr[1, 2, 1], arr[2, 2, 1],
    arr[1, 1, 2], arr[2, 1, 2], arr[1, 2, 2], arr[2, 2, 2],
    tol = tol
  )
}

.uc_rf_pairs <- function() {
  data.frame(id = 1:4, b0 = c(0L, 1L, 0L, 1L), b1 = c(0L, 0L, 1L, 1L))
}

#' Generate all 16 symmetries of {0,1}^3 (Z_2^3 flips + Y <-> Z swap)
uc_symmetries <- function() {
  if (!is.null(.uc_env$sym_perms)) return(.uc_env$sym_perms)
  rf <- .uc_rf_pairs()
  perm_p <- function(fx, fy, fz, swap_yz) {
    pp <- integer(8)
    for (x in 0:1) for (y in 0:1) for (z in 0:1) {
      nx <- if (fx) 1L - x else x
      ny <- if (fy) 1L - y else y
      nz <- if (fz) 1L - z else z
      if (swap_yz) { tmp <- ny; ny <- nz; nz <- tmp }
      pp[uc_idx(x, y, z)] <- uc_idx(nx, ny, nz)
    }
    pp
  }
  perm_rf <- function(fx, flip_val) {
    pr <- integer(4)
    for (i in 1:4) {
      b0 <- rf$b0[i]; b1 <- rf$b1[i]
      if (fx) { tmp <- b0; b0 <- b1; b1 <- tmp }
      if (flip_val) { b0 <- 1L - b0; b1 <- 1L - b1 }
      pr[i] <- 1L + b0 + 2L * b1
    }
    pr
  }
  perm_M <- function(fx, fy, fz, swap_yz) {
    pz <- perm_rf(fx, fz); py <- perm_rf(fx, fy)
    pm <- integer(16)
    for (i in 1:4) for (j in 1:4) {
      ni <- if (swap_yz) py[j] else pz[i]
      nj <- if (swap_yz) pz[i] else py[j]
      pm[i + 4L * (j - 1L)] <- ni + 4L * (nj - 1L)
    }
    pm
  }
  out <- list()
  for (fx in c(FALSE, TRUE)) for (fy in c(FALSE, TRUE)) {
    for (fz in c(FALSE, TRUE)) for (sw in c(FALSE, TRUE)) {
      out[[length(out) + 1L]] <- list(
        pp = perm_p(fx, fy, fz, sw),
        pm = perm_M(fx, fy, fz, sw),
        label = sprintf("fx=%d,fy=%d,fz=%d,sw=%d", fx, fy, fz, sw)
      )
    }
  }
  .uc_env$sym_perms <- out
  out
}

#' Build and cache the 204 canonical mixed (p, M) bipartite cut facets and 24 orbits
uc_build_cuts <- function() {
  if (!is.null(.uc_env$cuts_cache)) return(.uc_env$cuts_cache)
  if (!requireNamespace("rcdd", quietly = TRUE)) {
    stop("Package 'rcdd' is required for exact facet enumeration.")
  }
  rf <- .uc_rf_pairs()

  # Transport polytope V-representation (32 extreme points over 8 p-coords + 16 M-coords)
  T_mat <- matrix(0, nrow = 8, ncol = 32)
  S_mat <- matrix(0, nrow = 16, ncol = 32)
  col <- 0L
  for (iz in 1:4) for (iy in 1:4) for (x in 0:1) {
    col <- col + 1L
    z <- if (x == 0L) rf$b0[iz] else rf$b1[iz]
    y <- if (x == 0L) rf$b0[iy] else rf$b1[iy]
    T_mat[uc_idx(x, y, z), col] <- 1
    S_mat[iz + 4L * (iy - 1L), col] <- 1
  }
  H <- rcdd::scdd(rcdd::makeV(rcdd::d2q(t(rbind(T_mat, S_mat)))))
  ineq <- H$output[H$output[, 1] == "0", , drop = FALSE]
  b_vec <- round(rcdd::q2d(ineq[, 2]))
  P_mat <- round(rcdd::q2d(ineq[, 3:10]))
  M_mat <- round(rcdd::q2d(ineq[, 11:26]))
  mixed <- which(apply(P_mat != 0, 1, any) & apply(M_mat != 0, 1, any))

  # Match each facet to canonical binary bipartite cut form (M_k * vec(alpha x beta) <= P_k * p)
  yz_pairs <- expand.grid(y = 0:1, z = 0:1)
  subsets4 <- as.matrix(expand.grid(c(0L, 1L), c(0L, 1L), c(0L, 1L), c(0L, 1L)))
  P_256 <- matrix(0, nrow = 256, ncol = 8)
  M_256 <- matrix(0, nrow = 256, ncol = 16)
  row <- 0L
  for (i0 in 1:16) {
    u0 <- subsets4[i0, ]
    for (i1 in 1:16) {
      u1 <- subsets4[i1, ]; row <- row + 1L
      for (k in which(u0 == 1L)) P_256[row, uc_idx(0L, yz_pairs$y[k], yz_pairs$z[k])] <- 1
      for (k in which(u1 == 1L)) P_256[row, uc_idx(1L, yz_pairs$y[k], yz_pairs$z[k])] <- 1
      for (k0 in which(u0 == 1L)) for (k1 in which(u1 == 1L)) {
        iz <- 1L + yz_pairs$z[k0] + 2L * yz_pairs$z[k1]
        iy <- 1L + yz_pairs$y[k0] + 2L * yz_pairs$y[k1]
        M_256[row, iz + 4L * (iy - 1L)] <- 1
      }
    }
  }

  canon_P <- matrix(0, length(mixed), 8)
  canon_M <- matrix(0, length(mixed), 16)
  for (k in seq_along(mixed)) {
    r <- mixed[k]
    for (j in 1:256) {
      dp <- P_256[j, ] - P_mat[r, ]
      dm <- (-M_256[j, ]) - M_mat[r, ]
      if (length(unique(dp)) == 1L && length(unique(dm)) == 1L && (dp[1] + dm[1] == b_vec[r])) {
        canon_P[k, ] <- P_256[j, ]
        canon_M[k, ] <- M_256[j, ]
        break
      }
    }
  }

  # Partition into 24 Z_2^3 x Z_2 symmetry orbits
  syms <- uc_symmetries()
  keys <- sapply(seq_len(nrow(canon_P)), function(k) paste(c(canon_P[k, ], canon_M[k, ]), collapse = ","))
  orbit <- integer(nrow(canon_P))
  for (k in seq_len(nrow(canon_P))) {
    if (orbit[k] != 0L) next
    mems <- sort(unique(na.omit(sapply(syms, function(g) {
      match(paste(c(canon_P[k, ][order(g$pp)], canon_M[k, ][order(g$pm)]), collapse = ","), keys)
    }))))
    orbit[mems] <- max(orbit) + 1L
  }

  v_st <- c(1, -1, -1, 1)
  D0 <- as.numeric(canon_M %*% as.numeric(outer(v_st, v_st)))
  decoupled_orbits <- c(1L, 5L, 7L, 9L, 10L, 11L, 15L, 16L, 23L)
  sufficient_126_orbits <- c(decoupled_orbits, 24L, 17L, 14L, 21L)

  res <- list(
    P = canon_P,
    M = canon_M,
    orbit = orbit,
    D0 = D0,
    decoupled_orbits = decoupled_orbits,
    relaxation_126_orbits = sufficient_126_orbits,
    rows_decoupled_104 = which(orbit %in% decoupled_orbits),
    rows_relaxation_126 = which(orbit %in% sufficient_126_orbits),
    rows_evans = which(orbit == 1L),
    rows_orbit7 = which(orbit == 7L),
    rows_orbit14 = which(orbit == 14L),
    rows_orbit24 = which(orbit == 24L)
  )
  .uc_env$cuts_cache <- res
  res
}

#' Exact closed-form Evans (2012) Theorem 4.2 compatibility check & marginal intervals
uc_evans_bounds <- function(p, tol = 1e-12) {
  ev_xi <- function(xi) {
    p00 <- p[uc_idx(xi, 0L, 0L)]
    p01 <- p[uc_idx(xi, 0L, 1L)]
    p10 <- p[uc_idx(xi, 1L, 0L)]
    p11 <- p[uc_idx(xi, 1L, 1L)]
    lo <- p00 + p01
    hi <- 1 - p10 - p11
    if (lo > hi + tol) return(NULL)
    d1 <- (1 + p00 - p11)^2 - 4 * p00
    d2 <- (1 + p01 - p10)^2 - 4 * p01
    if (d1 < -tol || d2 < -tol) return(NULL)
    d1 <- max(0, d1); d2 <- max(0, d2)
    lo <- max(lo, ((1 + p00 - p11) - sqrt(d1)) / 2, ((1 + p01 - p10) - sqrt(d2)) / 2)
    hi <- min(hi, ((1 + p00 - p11) + sqrt(d1)) / 2, ((1 + p01 - p10) + sqrt(d2)) / 2)
    if (lo > hi + tol) return(NULL)
    lo <- max(0, min(1, lo)); hi <- max(lo, min(1, hi))
    list(b_lo = lo, b_hi = hi, p00 = p00, p01 = p01, p10 = p10, p11 = p11)
  }
  e0 <- ev_xi(0L)
  e1 <- ev_xi(1L)
  list(ok = (!is.null(e0) && !is.null(e1)), x0 = e0, x1 = e1)
}

#' Exact closed-form {Orbit 1, Orbit 7} polynomial inequality (uc_k159_poly in Lean)
#' Checked across all 16 symmetries of {0,1}^3. Returns TRUE if p passes, FALSE if refuted.
uc_k159_poly_check <- function(p, tol = 1e-12) {
  check_one <- function(q) {
    p000 <- q[uc_idx(0L, 0L, 0L)]; p100 <- q[uc_idx(1L, 0L, 0L)]
    p010 <- q[uc_idx(0L, 1L, 0L)]; p110 <- q[uc_idx(1L, 1L, 0L)]
    p001 <- q[uc_idx(0L, 0L, 1L)]; p101 <- q[uc_idx(1L, 0L, 1L)]
    p111 <- q[uc_idx(1L, 1L, 1L)]
    U141 <- p000 + p010 + p100 + p111
    U143 <- p000 + p001 + p100 + p111
    if (p101 > 0.5 + tol && p110 > tol &&
        U141 * (1 - p101) < p101 * p110 - tol &&
        U143 * (1 - p101) < p101 * p110 - tol) {
      if (p000 * p110 > U141 * U143 + tol) return(FALSE)
    }
    TRUE
  }
  for (g in uc_symmetries()) {
    if (!check_one(p[order(g$pp)])) return(list(ok = FALSE, symmetry = g$label))
  }
  list(ok = TRUE, symmetry = NULL)
}

#' Anti-diagonal 4-cell face cross-ratio check (antidiag_face_cross_ratio in Lean)
#' Checks whether p lies on any 4-cell anti-diagonal face (diag = 0, anti > 0) and violates a*b = c*d.
uc_antidiag_cross_ratio_check <- function(p, tol = 1e-10) {
  check_one <- function(q) {
    diag_sum <- q[uc_idx(0L,0L,0L)] + q[uc_idx(1L,0L,0L)] + q[uc_idx(0L,1L,1L)] + q[uc_idx(1L,1L,1L)]
    a <- q[uc_idx(0L,1L,0L)]; b <- q[uc_idx(0L,0L,1L)]
    c <- q[uc_idx(1L,1L,0L)]; d <- q[uc_idx(1L,0L,1L)]
    if (diag_sum <= tol && a > tol && b > tol && c > tol && d > tol) {
      if (abs(a * b - c * d) > tol) return(FALSE)
    }
    TRUE
  }
  for (g in uc_symmetries()) {
    if (!check_one(p[order(g$pp)])) return(list(ok = FALSE, symmetry = g$label))
  }
  list(ok = TRUE, symmetry = NULL)
}

#' Exact zero-optimization algebraic elimination of (s, t) given (a0, a1, b0, b1)
#' Implements binary_UC_iff_5d_t_eliminated + exact IVT/quadratic root scan over s.
uc_exact_st_check <- function(p, a0, a1, b0, b1, cut_rows = NULL, tol = 1e-10) {
  cuts <- uc_build_cuts()
  if (is.null(cut_rows)) cut_rows <- seq_len(nrow(cuts$P))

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

#' Verify an explicit (alpha, beta) witness against all 204 cuts AND exact transport LP
uc_verify_witness <- function(p, alpha, beta, cut_rows = NULL) {
  if (!requireNamespace("lpSolve", quietly = TRUE)) {
    stop("Package 'lpSolve' is required for transport LP verification.")
  }
  cuts <- uc_build_cuts()
  if (is.null(cut_rows)) cut_rows <- seq_len(nrow(cuts$P))
  alpha <- pmax(0, as.numeric(alpha))
  beta <- pmax(0, as.numeric(beta))
  if (sum(alpha) <= 0 || sum(beta) <= 0) {
    return(list(cut_violation = Inf, lp_l_inf_error = Inf, q = NULL))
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
    return(list(cut_violation = cut_viol, lp_l_inf_error = Inf, q = NULL))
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
    G0 <- rbind(G0, Ga); h0 <- c(h0, -ate_range[1], ate_range[2])
  }
  up <- rep(1, nv); if (nate > 0L) up[nv0 + nslack + 1:2] <- max(2, 1 + max(abs(ate_range)))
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
  list(resid = resid, alpha = alpha, beta = beta)
}

# Alternating exact LPs: fix beta and choose the best alpha, then fix alpha and choose beta.
.uc_polish <- function(prob, alpha, beta, iters = 8L, tol = 1e-10) {
  best <- .uc_candidate_resid(prob, alpha, beta)
  for (it in seq_len(iters)) {
    if (best$resid <= tol) break
    b1 <- .uc_full_box(); b1$bL <- b1$bU <- best$beta
    r1 <- .uc_node_lp(prob, b1)
    if (r1$status == 0L) {
      c1 <- .uc_candidate_resid(prob, r1$x[1:4], best$beta)
      if (c1$resid < best$resid) best <- c1
    }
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
  lo[1:4] <- aL; up[1:4] <- aU; lo[5:8] <- bL; up[5:8] <- bU
  list(Aeq = q(prob$Aeq), beq = beq, G = q(rbind(prob$G0, br$G)), h = c(h0, hb), lo = lo, up = up)
}

# Rational lower bound on the node LP optimum from (possibly inexact) duals. Valid for
# any duals: c'v >= b'y - h'z + sum_j min(d_j lo_j, d_j up_j), d = c - Aeq'y + G'z, z >= 0.
.uc_safe_bound <- function(prob, box, node) {
  neq <- nrow(prob$Aeq)
  ng <- nrow(node$G)
  if (is.null(node$duals) || length(node$duals) < neq + ng ||
      any(!is.finite(node$duals[seq_len(neq + ng)]))) {
    return(gmp::as.bigq(0))
  }
  y <- gmp::as.bigq(node$duals[seq_len(neq)])
  z <- gmp::as.bigq(pmax(0, -node$duals[neq + seq_len(ng)]))
  ex <- .uc_exact_rows(prob, box)
  d <- gmp::as.bigq(prob$cvec) - gmp::`%*%`(t(ex$Aeq), y) + gmp::`%*%`(t(ex$G), z)
  dl <- d * ex$lo; du <- d * ex$up
  m <- dl; sel <- du < dl; m[sel] <- du[sel]
  sum(m) + sum(ex$beq * y) - sum(ex$h * z)
}

# Fallback: solve the node LP exactly in rationals with rcdd::lpcdd.
.uc_lpcdd_bound <- function(prob, box) {
  ex <- .uc_exact_rows(prob, box)
  nv <- prob$nv
  I <- gmp::as.bigq(diag(nv))
  a1 <- rbind(ex$G, -I, I); b1 <- c(ex$h, -ex$lo, ex$up)
  h <- rcdd::makeH(matrix(as.character(a1), nrow(a1)), as.character(b1),
                   matrix(as.character(ex$Aeq), nrow(ex$Aeq)), as.character(ex$beq))
  out <- rcdd::lpcdd(h, as.character(gmp::as.bigq(prob$cvec)), minimize = TRUE)
  if (out$solution.type == "Optimal") return(gmp::as.bigq(out$optimal.value))
  if (out$solution.type %in% c("Inconsistent", "StrucInconsistent")) return(gmp::as.bigq(1))
  gmp::as.bigq(0)
}

#' Whether a fast certificate is valid for the active constraint set
#'
#' Evans 4.2 is exactly the 8 Orbit-1 cuts; uc_k159_poly uses cuts 99, 127, 176
#' (Orbit 1) and 141, 143 (Orbit 7) and their symmetric images; the cross-ratio
#' law is proved from the full bilinear model, so it is valid in full mode only.
uc_certificate_allowed <- function(cert, mode = c("full", "relaxation"), cut_rows = NULL) {
  mode <- match.arg(mode)
  if (mode == "full") return(TRUE)
  orbs <- unique(uc_build_cuts()$orbit[cut_rows])
  switch(cert,
         evans = 1L %in% orbs,
         k159 = all(c(1L, 7L) %in% orbs),
         cross_ratio = FALSE,
         stop("unknown certificate: ", cert))
}

.uc_as_exact_p <- function(p) {
  if (inherits(p, "bigq")) return(p)
  q <- gmp::as.bigq(as.numeric(p))
  q / sum(q)
}

#' Certified UC membership (full mode) or relaxation feasibility (spatial branch-and-bound)
#'
#' @param p Length-8 distribution in canonical order; numeric, or gmp::bigq for an exact rational p.
#' @param mode "full" (exact transport constraints) or "relaxation" (the cuts in cut_rows).
#' @param cut_rows Cut rows of uc_build_cuts() for relaxation mode.
#' @param ate_range Optional c(lo, hi): only realizations with ATE = P(Y(1)=1) - P(Y(0)=1) in [lo, hi].
#' @param max_nodes,time_limit Search budget; when exhausted the status is "unknown".
#' @param tol_prune Floating-point mode discards a box when its relaxed residual exceeds this.
#' @param tol_member A candidate is accepted when its exact residual is at most this.
#' @param exact Discard boxes only on bounds verified in exact rational arithmetic.
#' @param certificates Use the fast certificates allowed for the mode (not used in exact mode).
#' @param warm_start Optional list of list(alpha, beta) candidates to check first.
#' @return list(status, certificate, mode, exact, distance_lb, witness, budget).
#'   status is "member" / "non_member" / "unknown" (full) or "passes" / "fails" / "unknown"
#'   (relaxation). distance_lb is a lower bound on the L1 residual (full mode: the L1
#'   distance from p to the UC model), rigorous in exact mode.
uc_certify <- function(p, mode = c("full", "relaxation"), cut_rows = NULL, ate_range = NULL,
                       max_nodes = 20000L, time_limit = Inf, tol_prune = 1e-7, tol_member = 1e-10,
                       exact = FALSE, certificates = TRUE, warm_start = NULL, verbose = FALSE) {
  mode <- match.arg(mode)
  t_start <- proc.time()[["elapsed"]]
  if (inherits(p, "bigq")) {
    if (length(p) != 8L || any(p < 0) || sum(p) != 1) stop("p must be a rational distribution of length 8.")
    p_exact <- p; p <- as.numeric(p)
  } else {
    p <- as.numeric(p)
    if (length(p) != 8L || any(!is.finite(p)) || any(p < -1e-12) || abs(sum(p) - 1) > 1e-9)
      stop("p must be a valid length-8 probability distribution summing to 1.")
    p <- pmax(0, p); p <- p / sum(p)
    p_exact <- if (exact) .uc_as_exact_p(p) else NULL
  }
  if (mode == "full") cut_rows <- NULL
  ok_lab <- if (mode == "full") "member" else "passes"
  no_lab <- if (mode == "full") "non_member" else "fails"
  lps <- 0L; fallbacks <- 0L; lp_failures <- 0L
  done <- function(status, certificate, distance_lb = NA_real_, witness = NULL, nodes = 0L,
                   open = 0L, min_open = NA_real_) {
    list(status = status, certificate = certificate, mode = mode, exact = exact,
         distance_lb = distance_lb, witness = witness,
         budget = list(nodes = nodes, lps = lps, seconds = proc.time()[["elapsed"]] - t_start,
                       open_nodes = open, min_open_bound = min_open,
                       exact_fallbacks = fallbacks, lp_failures = lp_failures))
  }
  if (certificates && !exact) {
    rows_chk <- if (mode == "full") NULL else cut_rows
    if (uc_certificate_allowed("evans", mode, rows_chk) && !uc_evans_bounds(p)$ok) return(done(no_lab, "evans"))
    if (uc_certificate_allowed("cross_ratio", mode, rows_chk) && !uc_antidiag_cross_ratio_check(p)$ok)
      return(done(no_lab, "cross_ratio"))
    if (uc_certificate_allowed("k159", mode, rows_chk) && !uc_k159_poly_check(p)$ok) return(done(no_lab, "k159"))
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
  witness_of <- function(c0) list(alpha = c0$alpha, beta = c0$beta, residual = c0$resid,
                                  ate = c0$beta[3] - c0$beta[2])
  for (ws in warm_start) {
    c0 <- .uc_candidate_resid(prob, ws$alpha, ws$beta); lps <- lps + 1L
    if (c0$resid <= tol_member && ate_ok(c0$beta)) return(done(ok_lab, "witness", witness = witness_of(c0)))
  }
  # Bound used to discard a box, or NA when the box must be kept.
  prune_bound <- function(box, node) {
    if (node$status != 0L) { lp_failures <<- lp_failures + 1L; return(NA_real_) }
    if (node$obj <= tol_prune) return(NA_real_)
    if (!exact) return(node$obj)
    lb <- .uc_safe_bound(prob, box, node)
    if (lb > 0) return(as.numeric(lb))
    fallbacks <<- fallbacks + 1L
    lb2 <- .uc_lpcdd_bound(prob, box)
    if (lb2 > 0) as.numeric(lb2) else NA_real_
  }
  root <- .uc_full_box()
  node <- .uc_node_lp(prob, root, sens = exact); lps <- lps + 1L
  lb <- prune_bound(root, node)
  if (!is.na(lb)) return(done(no_lab, if (exact) "bnb_exact" else "bnb", distance_lb = lb))
  boxes <- list(root); xs <- list(if (node$status == 0L) node$x else NULL)
  bnd <- if (node$status == 0L) node$obj else 0; alive <- TRUE
  distance_lb <- Inf; nodes <- 0L
  repeat {
    live <- which(alive)
    if (!length(live)) break
    k <- live[which.min(bnd[live])]
    alive[k] <- FALSE
    nodes <- nodes + 1L
    if (nodes > max_nodes || proc.time()[["elapsed"]] - t_start > time_limit) {
      return(done("unknown", NA_character_, nodes = nodes - 1L, open = length(live), min_open = bnd[k]))
    }
    box <- boxes[[k]]; x <- xs[[k]]
    if (!is.null(x)) {
      alpha <- x[1:4]; beta <- x[5:8]
      c0 <- .uc_candidate_resid(prob, alpha, beta); lps <- lps + 1L
      if (c0$resid > tol_member && bnd[k] < 1e-6 && nodes %% 25L == 1L) {
        c0 <- .uc_polish(prob, alpha, beta, tol = tol_member); lps <- lps + 17L
      }
      if (c0$resid <= tol_member && ate_ok(c0$beta)) {
        return(done(ok_lab, "witness", witness = witness_of(c0), nodes = nodes, open = length(live) - 1L))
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
    for (side in 1:2) {
      nb <- box
      if (split_a) {
        mid <- 0.5 * (box$aL[i] + box$aU[i]); if (side == 1L) nb$aU[i] <- mid else nb$aL[i] <- mid
      } else {
        mid <- 0.5 * (box$bL[j] + box$bU[j]); if (side == 1L) nb$bU[j] <- mid else nb$bL[j] <- mid
      }
      if (!.uc_box_ok(nb)) next
      nd <- .uc_node_lp(prob, nb, sens = exact); lps <- lps + 1L
      lb <- prune_bound(nb, nd)
      if (!is.na(lb)) { distance_lb <- min(distance_lb, lb); next }
      boxes[[length(boxes) + 1L]] <- nb
      xs[[length(xs) + 1L]] <- if (nd$status == 0L) nd$x else NULL
      bnd <- c(bnd, if (nd$status == 0L) nd$obj else bnd[k]); alive <- c(alive, TRUE)
    }
    if (verbose && nodes %% 500L == 0L) {
      message(sprintf("uc_certify: %d nodes, %d open, bound %.3g", nodes, sum(alive), bnd[k]))
    }
  }
  done(no_lab, if (exact) "bnb_exact" else "bnb", distance_lb = distance_lb, nodes = nodes)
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
           list(kind = "relaxation", rows = sort(unique(as.integer(cut_rows))))
         })
}

# Gated fast certificates. Returns NULL, or list(certificate, stage) when p is refuted.
.uc_fast_certificates <- function(p, kind, rows, pure = FALSE) {
  if (uc_certificate_allowed("evans", kind, rows) && !uc_evans_bounds(p)$ok) {
    return(list(certificate = "evans", stage = "evans_4.2"))
  }
  if (pure) return(NULL)
  if (uc_certificate_allowed("cross_ratio", kind, rows)) {
    cr <- uc_antidiag_cross_ratio_check(p)
    if (!cr$ok) return(list(certificate = "cross_ratio", stage = paste0("antidiag_cross_ratio:", cr$symmetry)))
  }
  if (uc_certificate_allowed("k159", kind, rows)) {
    k159 <- uc_k159_poly_check(p)
    if (!k159$ok) return(list(certificate = "k159", stage = paste0("uc_k159_poly:", k159$symmetry)))
  }
  NULL
}

# Witness check for a candidate: transport residual (full) or total cut violation (relaxation).
.uc_accept <- function(prob, alpha, beta) .uc_candidate_resid(prob, alpha, beta)

# Heuristic witness search over the Evans box (warm start for uc_certify).
# delta = NULL searches (b0, b1, a0, a1); otherwise b1 = b0 - delta and (b0, a0, a1).
.uc_search_witness <- function(p, rows, prob, n_restarts = 25L, seed = 42L, delta = NULL, tol_member = 1e-10) {
  ev <- uc_evans_bounds(p)
  if (!ev$ok) return(list(found = FALSE, merit = -Inf))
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
    r <- uc_exact_st_check(p, a0, a1, b0, b1, cut_rows = rows, tol = 1e-12)
    if (!r$ok || is.na(r$s) || is.na(r$t)) return(list(merit = r$margin, ab = c(a0, a1, b0, b1)))
    alpha <- c(r$s, a1 - r$s, a0 - r$s, 1 - a0 - a1 + r$s)
    beta <- c(r$t, b1 - r$t, b0 - r$t, 1 - b0 - b1 + r$t)
    mn <- min(alpha, beta)
    list(merit = if (mn < -1e-10) mn else max(0, r$margin), alpha = alpha, beta = beta, ab = c(a0, a1, b0, b1))
  }
  best <- list(merit = -Inf)
  try_u <- function(u) {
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
  for (i in seq_len(nrow(starts))) if (try_u(starts[i, ])) return(best)
  if (n_restarts > 0L) {
    if (!is.null(seed)) set.seed(seed)
    for (rr in seq_len(n_restarts)) {
      fit <- optim(runif(dims), function(u) -eval_u(u)$merit + 10 * sum(pmax(0, -u) + pmax(0, u - 1)),
                   method = "Nelder-Mead", control = list(maxit = 200))
      if (try_u(fit$par)) return(best)
    }
  }
  # Polish the best endpoint with alternating exact LPs (full mode, no ATE constraint).
  if (!is.null(best$ab) && prob$mode == "full" && is.null(delta)) {
    ab <- best$ab
    s0 <- 0.5 * (max(0, ab[1] + ab[2] - 1) + min(ab[1], ab[2]))
    t0 <- 0.5 * (max(0, ab[3] + ab[4] - 1) + min(ab[3], ab[4]))
    al <- c(s0, ab[2] - s0, ab[1] - s0, 1 - ab[1] - ab[2] + s0)
    be <- c(t0, ab[4] - t0, ab[3] - t0, 1 - ab[3] - ab[4] + t0)
    c0 <- .uc_polish(prob, al, be, tol = tol_member)
    if (c0$resid <= tol_member) return(c(best, list(found = TRUE, cand = c0)))
  }
  c(best, list(found = FALSE))
}

#' Certified binary (2x2x2) UC membership check
#'
#' Runs the fast certificates allowed for the mode, then a heuristic witness search,
#' then (if no witness is found and certify = TRUE) the spatial branch-and-bound
#' uc_certify(). "Not found by the heuristic" is never reported as non-membership.
#'
#' @param p Canonical 8-vector probability distribution (e.g. from uc_dist()).
#' @param mode "full" (UC membership), or a relaxation: "relaxation_126" (9 decoupled
#'   orbits + {24, 17, 14, 21}), "decoupled_104" (9 decoupled orbits), "evans_only"
#'   (Orbit 1 = Evans 4.2), or "custom" (the cuts in cut_rows).
#' @param n_restarts Nelder-Mead restarts of the heuristic witness search.
#' @param seed RNG seed for the restarts.
#' @param cut_rows Cut rows for mode = "custom".
#' @param pure Use only the cuts themselves (Evans only, which is exactly Orbit 1), no
#'   side certificates.
#' @param certify Run uc_certify() when the heuristic finds no witness.
#' @param exact Exact-arithmetic certification (see uc_certify()).
#' @param max_nodes,time_limit Budget for uc_certify().
#' @param tol_member Witness acceptance tolerance on the exact residual.
#' @param tol_prune Pruning threshold of uc_certify() (floating-point mode).
#' @param escalate When uc_certify() returns "unknown", retry once in exact mode with
#'   tol_prune = 1e-11 (budget escalate_nodes / escalate_time). This settles distributions
#'   whose distance to the model lies between tol_member and tol_prune.
#' @return List with status ("member" / "non_member" / "unknown" in full mode;
#'   "passes" / "fails" / "unknown" for relaxations), in_uc (full mode only: TRUE / FALSE /
#'   NA), certificate, stage, margin (best heuristic merit), alpha, beta, verification,
#'   distance_lb, budget.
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
  if (inherits(p, "bigq")) {
    if (length(p) != 8L || any(p < 0) || sum(p) != 1) stop("p must be a rational distribution of length 8.")
    p <- as.numeric(p)
  } else {
    p <- as.numeric(p)
    if (length(p) != 8L || any(!is.finite(p)) || any(p < -1e-12) || abs(sum(p) - 1) > 1e-9) {
      stop("p must be a valid length-8 probability distribution summing to 1.")
    }
    p <- pmax(0, p); p <- p / sum(p)
  }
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

#' Sample certified true sparse UC distributions
uc_sample_true <- function(n = 1L, alpha_shape = 0.2, seed = NULL) {
  if (!is.null(seed)) set.seed(seed)
  rf <- .uc_rf_pairs()
  draws <- vector("list", n)
  for (k in seq_len(n)) {
    al <- rgamma(4, alpha_shape); al <- al / sum(al)
    be <- rgamma(4, alpha_shape); be <- be / sum(be)
    px_mat <- matrix(runif(16), 4, 4)
    p_true <- numeric(8)
    for (rz in 1:4) for (ry in 1:4) {
      m <- al[rz] * be[ry]
      px0 <- px_mat[rz, ry]
      p_true[uc_idx(0L, rf$b0[ry], rf$b0[rz])] <- p_true[uc_idx(0L, rf$b0[ry], rf$b0[rz])] + px0 * m
      p_true[uc_idx(1L, rf$b1[ry], rf$b1[rz])] <- p_true[uc_idx(1L, rf$b1[ry], rf$b1[rz])] + (1 - px0) * m
    }
    names(p_true) <- c("p000", "p100", "p010", "p110", "p001", "p101", "p011", "p111")
    draws[[k]] <- list(p = p_true, alpha = al, beta = be, ate = uc_ate_from_beta(be))
  }
  if (n == 1L) draws[[1L]] else draws
}

#' Compute the ATE P(Y(1)=1) - P(Y(0)=1) from a response-function distribution beta
#' Indexing: beta = (beta(00), beta(10), beta(01), beta(11)) = (t, b1-t, b0-t, 1-b0-b1+t),
#' so P(Y(1)=1) = beta[3] + beta[4] = 1 - b1 and P(Y(0)=1) = beta[2] + beta[4] = 1 - b0.
uc_ate_from_beta <- function(beta) {
  beta <- as.numeric(beta)
  beta[3] - beta[2]
}

#' Closed-form Evans (2012) Theorem 4.2 bounds on ATE = P(Y(1)=1) - P(Y(0)=1)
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

#' Feasibility of a fixed ATE value delta = P(Y(1)=1) - P(Y(0)=1)
#'
#' Fast certificates and the Evans 4.2 interval first, then a heuristic search with
#' b1 = b0 - delta (formalized in BinaryCubeATE.lean: inUCModelATE_iff_4d_t_eliminated),
#' then (certify = TRUE) uc_certify() restricted to ATE = delta.
#' @return List with status ("feasible" / "infeasible" / "unknown"), feasible (TRUE /
#'   FALSE / NA), delta, certificate, stage, margin, alpha, beta, ate_witness,
#'   verification, distance_lb, budget.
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
  if (inherits(p, "bigq")) {
    if (length(p) != 8L || any(p < 0) || sum(p) != 1) stop("p must be a rational distribution of length 8.")
    p <- as.numeric(p)
  } else {
    p <- as.numeric(p)
    if (length(p) != 8L || any(!is.finite(p)) || any(p < -1e-12) || abs(sum(p) - 1) > 1e-9) {
      stop("p must be a valid length-8 probability distribution summing to 1.")
    }
    p <- pmax(0, p); p <- p / sum(p)
  }
  p_cert <- if (exact && inherits(p_in, "bigq")) p_in else p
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

#' Certify that no realization of p has ATE in [lo, hi]
#' @return List with status ("gap" when certified, "not_gap" with a witness, or
#'   "unknown") and the uc_certify() result.
uc_ate_gap_certify <- function(p, lo, hi, exact = FALSE, max_nodes = 20000L, time_limit = Inf,
                               tol_member = 1e-10) {
  cr <- uc_certify(p, ate_range = c(lo, hi), max_nodes = max_nodes, time_limit = time_limit,
                   tol_member = tol_member, exact = exact, certificates = FALSE)
  list(status = switch(cr$status, non_member = "gap", member = "not_gap", "unknown"),
       interval = c(lo, hi), certify = cr)
}

#' Certified bracket for the largest (side = "upper") or smallest (side = "lower") ATE
#'
#' Branch-and-bound on the ATE over the McCormick relaxation with exact transport.
#' Incumbents come from the exact LP that fixes alpha, so `inner` is attained by a
#' verified realization; `outer` is a relaxation bound (valid up to LP tolerance). With
#' exact = TRUE, a final uc_certify() run proves in rational arithmetic that no
#' realization has an ATE beyond `outer_exact`.
#' @return list(side, inner, outer, outer_exact, witness, nodes, complete).
uc_ate_bracket <- function(p, side = c("upper", "lower"), gap_tol = 1e-4, max_nodes = 30000L,
                           time_limit = Inf, exact = FALSE, tol_member = 1e-10, init_witness = NULL) {
  side <- match.arg(side)
  sgn <- if (side == "upper") 1 else -1
  p <- as.numeric(p); p <- pmax(0, p); p <- p / sum(p)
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
      g <- uc_ate_gap_certify(p, rng[1], rng[2], exact = TRUE, tol_member = tol_member)
      if (g$status == "gap") outer_exact <- thr
    } else {
      outer_exact <- 1
    }
  }
  list(side = side, inner = sgn * inc, outer = sgn * outer,
       outer_exact = if (is.na(outer_exact)) NA_real_ else sgn * outer_exact,
       witness = inc_w, nodes = nodes, complete = complete)
}

#' Certified bounds on ATE = P(Y(1)=1) - P(Y(0)=1) and certified gaps in the identified set
#'
#' @param p Canonical 8-vector probability distribution.
#' @param grid_n Number of grid points between the inner bounds used to look for gaps.
#' @param gap_tol Tolerance of the ATE brackets and margin of the gap intervals.
#' @param exact Certify the outer bounds and gaps in exact arithmetic.
#' @return List with status (membership of p), in_uc, evans_bounds, inner (witnessed
#'   ATE values), outer (relaxation bounds; outer_exact when exact = TRUE), uc_bounds
#'   (= inner), certified_gaps (intervals with no feasible ATE), disconnected (TRUE only
#'   if a certified gap lies between two witnessed values), connectedness
#'   ("not_certified"), grid, grid_status, feasible, witnesses.
uc_ate_bounds <- function(p,
                          grid_n = 21L,
                          gap_tol = 1e-4,
                          exact = FALSE,
                          n_restarts = 25L,
                          seed = 42L,
                          max_nodes = 30000L) {
  ev <- uc_evans_ate_bounds(p)
  empty <- list(evans_bounds = c(NA_real_, NA_real_), inner = c(NA_real_, NA_real_),
                outer = c(NA_real_, NA_real_), uc_bounds = c(NA_real_, NA_real_), certified_gaps = list(),
                disconnected = FALSE, connectedness = "not_certified", grid = numeric(0),
                grid_status = character(0), feasible = logical(0), witnesses = NULL)
  if (!ev$ok) return(c(list(status = "non_member", in_uc = FALSE), empty))
  mem <- uc_membership_check(p, n_restarts = n_restarts, seed = seed, max_nodes = max_nodes)
  if (mem$status != "member") {
    res <- c(list(status = mem$status, in_uc = mem$in_uc), empty)
    res$evans_bounds <- c(ev$ate_lo, ev$ate_hi)
    return(res)
  }
  w_init <- if (!is.null(mem$alpha) && !is.null(mem$beta)) list(alpha = mem$alpha, beta = mem$beta) else NULL
  hi <- uc_ate_bracket(p, "upper", gap_tol = gap_tol, exact = exact, max_nodes = max_nodes, init_witness = w_init)
  lo <- uc_ate_bracket(p, "lower", gap_tol = gap_tol, exact = exact, max_nodes = max_nodes, init_witness = w_init)
  inner <- c(lo$inner, hi$inner)
  grid <- sort(unique(c(seq(inner[1], inner[2], length.out = grid_n),
                        if (inner[1] < 0 && 0 < inner[2]) 0 else numeric(0))))
  gs <- vapply(grid, function(d) {
    if (d == inner[1] || d == inner[2]) return("feasible")
    uc_ate_feasible(p, d, n_restarts = n_restarts, seed = seed, max_nodes = max_nodes)$status
  }, character(1))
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
      g <- uc_ate_gap_certify(p, left + gap_tol, right - gap_tol, exact = exact, max_nodes = max_nodes)
      if (g$status == "gap") got <- c(left + gap_tol, right - gap_tol)
    }
    if (is.null(got)) {
      g <- uc_ate_gap_certify(p, grid[a], grid[b], exact = exact, max_nodes = max_nodes)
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
       uc_bounds = inner,
       certified_gaps = gaps,
       disconnected = any(vapply(gaps, function(g) g[1] > inner[1] && g[2] < inner[2], logical(1))),
       connectedness = "not_certified",
       grid = grid, grid_status = gs, feasible = gs == "feasible",
       witnesses = list(lo = lo$witness, hi = hi$witness))
}
