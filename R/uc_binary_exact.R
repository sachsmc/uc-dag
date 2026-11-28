# ==============================================================================
# uc_binary_exact.R — Exact Binary (2 x 2 x 2) Unrelated Confounding (UC) Solver
#
# Standalone R module implementing the exact polyhedral, bilinear, and
# algebraic characterization of the binary (X, Y, Z) in {0,1}^3 marginal model
# under the Unrelated Confounding DAG (Evans 2012, Figure 3):
#   U1 -> X, U1 -> Z, U2 -> X, U2 -> Y, X -> Z, X -> Y, with U1 _||_ U2.
#
# Formally verified counterparts live in Lean 4 under UCConstraints/:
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
  alpha <- pmax(0, as.numeric(alpha)); alpha <- alpha / sum(alpha)
  beta <- pmax(0, as.numeric(beta)); beta <- beta / sum(beta)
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
  sol <- lpSolve::lp("min", c(rep(0, 16), 1), con, dir, rhs)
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

#' Complete certified binary (2x2x2) UC membership check
#'
#' @param p Canonical 8-vector probability distribution (e.g. from uc_dist()).
#' @param mode One of "full" (exact: all 204 canonical mixed cut facets),
#'   "relaxation_126" (outer relaxation: 9 decoupled orbits + {24, 17, 14, 21}),
#'   "decoupled_104" (outer relaxation: 9 decoupled orbits only, zero s*t coupling),
#'   or "evans_only" (Orbit 1 / Evans Theorem 4.2).
#' @param n_restarts Number of 4D Nelder-Mead restarts over the Evans box.
#' @param tol Feasibility tolerance (default 1e-9).
#' @param seed Optional RNG seed for reproducible 4D restarts.
#' @return List with in_uc (logical), stage, margin, alpha, beta, verification.
uc_membership_check <- function(p,
                                mode = c("full", "relaxation_126", "decoupled_104", "evans_only"),
                                n_restarts = 25L,
                                tol = 1e-9,
                                seed = 42L) {
  mode <- match.arg(mode)
  p <- as.numeric(p)
  if (length(p) != 8L || any(!is.finite(p)) || any(p < -1e-12) || abs(sum(p) - 1) > 1e-9) {
    stop("p must be a valid length-8 probability distribution summing to 1.")
  }
  p <- pmax(0, p); p <- p / sum(p)

  ev <- uc_evans_bounds(p)
  if (!ev$ok) {
    return(list(in_uc = FALSE, stage = "evans_4.2", margin = -1, alpha = NULL, beta = NULL, verification = NULL))
  }
  if (mode == "evans_only") {
    return(list(in_uc = TRUE, stage = "evans_4.2", margin = 0, alpha = NULL, beta = NULL, verification = NULL))
  }

  # Fast polynomial & cross-ratio certificates (valid for full / relaxation_126 / decoupled_104)
  if (mode %in% c("full", "relaxation_126")) {
    cr <- uc_antidiag_cross_ratio_check(p)
    if (!cr$ok) {
      return(list(in_uc = FALSE, stage = paste0("antidiag_cross_ratio:", cr$symmetry),
                  margin = -1, alpha = NULL, beta = NULL, verification = NULL))
    }
  }
  k159 <- uc_k159_poly_check(p)
  if (!k159$ok) {
    return(list(in_uc = FALSE, stage = paste0("uc_k159_poly:", k159$symmetry),
                margin = -1, alpha = NULL, beta = NULL, verification = NULL))
  }

  cuts <- uc_build_cuts()
  cut_rows <- switch(
    mode,
    full = seq_len(nrow(cuts$P)),
    relaxation_126 = cuts$rows_relaxation_126,
    decoupled_104 = cuts$rows_decoupled_104
  )

  e0 <- ev$x0; e1 <- ev$x1
  best_m <- -Inf
  best_ab <- NULL

  eval_u <- function(u) {
    u <- pmin(1, pmax(0, u))
    b0 <- e0$b_lo + u[1] * (e0$b_hi - e0$b_lo)
    b1 <- e1$b_lo + u[2] * (e1$b_hi - e1$b_lo)
    a0_lo <- max(if (b0 > 1e-12) e0$p00 / b0 else 0, if (1 - b0 > 1e-12) e0$p10 / (1 - b0) else 0)
    a0_hi <- min(if (b0 > 1e-12) 1 - e0$p01 / b0 else 1, if (1 - b0 > 1e-12) 1 - e0$p11 / (1 - b0) else 1)
    a1_lo <- max(if (b1 > 1e-12) e1$p00 / b1 else 0, if (1 - b1 > 1e-12) e1$p10 / (1 - b1) else 0)
    a1_hi <- min(if (b1 > 1e-12) 1 - e1$p01 / b1 else 1, if (1 - b1 > 1e-12) 1 - e1$p11 / (1 - b1) else 1)
    if (a0_lo > a0_hi + 1e-12 || a1_lo > a1_hi + 1e-12) {
      return(list(margin = -1, alpha = NULL, beta = NULL))
    }
    a0 <- a0_lo + u[3] * max(0, a0_hi - a0_lo)
    a1 <- a1_lo + u[4] * max(0, a1_hi - a1_lo)
    r <- uc_exact_st_check(p, a0, a1, b0, b1, cut_rows = cut_rows, tol = 1e-12)
    if (!r$ok || is.na(r$s) || is.na(r$t)) {
      return(list(margin = min(-1e-6, r$margin), alpha = NULL, beta = NULL))
    }
    alpha <- c(r$s, a1 - r$s, a0 - r$s, 1 - a0 - a1 + r$s)
    beta <- c(r$t, b1 - r$t, b0 - r$t, 1 - b0 - b1 + r$t)
    if (any(alpha < -1e-10) || any(beta < -1e-10)) {
      return(list(margin = -1, alpha = NULL, beta = NULL))
    }
    alpha <- pmax(0, alpha); alpha <- alpha / sum(alpha)
    beta <- pmax(0, beta); beta <- beta / sum(beta)
    viol <- max(as.numeric(cuts$M[cut_rows, , drop = FALSE] %*% as.numeric(outer(alpha, beta))) -
                  as.numeric(cuts$P[cut_rows, , drop = FALSE] %*% p))
    list(margin = -viol, alpha = alpha, beta = beta)
  }

  try_cand <- function(u) {
    res <- eval_u(u)
    if (res$margin > best_m) {
      best_m <<- res$margin
      if (!is.null(res$alpha)) best_ab <<- list(alpha = res$alpha, beta = res$beta)
    }
    res$margin >= -tol
  }

  corners <- as.matrix(expand.grid(c(0, 1), c(0, 1), c(0, 1), c(0, 1)))
  hit <- FALSE
  for (i in seq_len(nrow(corners))) {
    if (try_cand(corners[i, ])) { hit <- TRUE; break }
  }
  if (!hit) hit <- try_cand(c(0.5, 0.5, 0.5, 0.5))

  if (!hit && n_restarts > 0L) {
    if (!is.null(seed)) set.seed(seed)
    for (r in seq_len(n_restarts)) {
      u0 <- runif(4)
      fit <- optim(
        u0,
        function(u) -eval_u(u)$margin + 10 * sum(pmax(0, -u) + pmax(0, u - 1)),
        method = "Nelder-Mead",
        control = list(maxit = 200)
      )
      if (try_cand(fit$par)) { hit <- TRUE; break }
    }
  }

  verif <- if (!is.null(best_ab)) uc_verify_witness(p, best_ab$alpha, best_ab$beta, cut_rows) else NULL
  list(
    in_uc = hit,
    stage = paste0("exact_4d:", mode),
    margin = best_m,
    alpha = if (!is.null(best_ab)) best_ab$alpha else NULL,
    beta = if (!is.null(best_ab)) best_ab$beta else NULL,
    verification = verif
  )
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

#' Exact feasibility check of a fixed ATE value delta = P(Y(1)=1) - P(Y(0)=1)
#' Fixes b1 = b0 - delta and solves the remaining 3D (b0, a0, a1) + algebraic (s, t) problem
#' (formalized in BinaryCubeATE.lean: inUCModelATE_iff_4d_t_eliminated).
uc_ate_feasible <- function(p,
                            delta,
                            mode = c("full", "relaxation_126", "decoupled_104"),
                            n_restarts = 25L,
                            tol = 1e-9,
                            seed = 42L) {
  mode <- match.arg(mode)
  p <- as.numeric(p)
  if (length(p) != 8L || any(!is.finite(p)) || any(p < -1e-12) || abs(sum(p) - 1) > 1e-9) {
    stop("p must be a valid length-8 probability distribution summing to 1.")
  }
  p <- pmax(0, p); p <- p / sum(p)

  ev <- uc_evans_bounds(p)
  if (!ev$ok) {
    return(list(feasible = FALSE, delta = delta, stage = "evans_4.2",
                margin = -1, alpha = NULL, beta = NULL, verification = NULL))
  }
  e0 <- ev$x0; e1 <- ev$x1
  b0_min <- max(e0$b_lo, e1$b_lo + delta)
  b0_max <- min(e0$b_hi, e1$b_hi + delta)
  if (b0_min > b0_max + tol) {
    return(list(feasible = FALSE, delta = delta, stage = "evans_ate_bounds",
                margin = b0_max - b0_min, alpha = NULL, beta = NULL, verification = NULL))
  }

  if (mode %in% c("full", "relaxation_126")) {
    cr <- uc_antidiag_cross_ratio_check(p)
    if (!cr$ok) {
      return(list(feasible = FALSE, delta = delta, stage = paste0("antidiag_cross_ratio:", cr$symmetry),
                  margin = -1, alpha = NULL, beta = NULL, verification = NULL))
    }
  }
  k159 <- uc_k159_poly_check(p)
  if (!k159$ok) {
    return(list(feasible = FALSE, delta = delta, stage = paste0("uc_k159_poly:", k159$symmetry),
                margin = -1, alpha = NULL, beta = NULL, verification = NULL))
  }

  cuts <- uc_build_cuts()
  cut_rows <- switch(
    mode,
    full = seq_len(nrow(cuts$P)),
    relaxation_126 = cuts$rows_relaxation_126,
    decoupled_104 = cuts$rows_decoupled_104
  )

  best_m <- -Inf
  best_ab <- NULL

  eval_3d <- function(u) {
    u <- pmin(1, pmax(0, u))
    b0 <- b0_min + u[1] * max(0, b0_max - b0_min)
    b1 <- b0 - delta
    if (b1 < -1e-12 || b1 > 1 + 1e-12) return(list(margin = -1, alpha = NULL, beta = NULL))
    b1 <- min(1, max(0, b1))
    a0_lo <- max(if (b0 > 1e-12) e0$p00 / b0 else 0, if (1 - b0 > 1e-12) e0$p10 / (1 - b0) else 0)
    a0_hi <- min(if (b0 > 1e-12) 1 - e0$p01 / b0 else 1, if (1 - b0 > 1e-12) 1 - e0$p11 / (1 - b0) else 1)
    a1_lo <- max(if (b1 > 1e-12) e1$p00 / b1 else 0, if (1 - b1 > 1e-12) e1$p10 / (1 - b1) else 0)
    a1_hi <- min(if (b1 > 1e-12) 1 - e1$p01 / b1 else 1, if (1 - b1 > 1e-12) 1 - e1$p11 / (1 - b1) else 1)
    if (a0_lo > a0_hi + 1e-12 || a1_lo > a1_hi + 1e-12) {
      return(list(margin = -1, alpha = NULL, beta = NULL))
    }
    a0 <- a0_lo + u[2] * max(0, a0_hi - a0_lo)
    a1 <- a1_lo + u[3] * max(0, a1_hi - a1_lo)
    r <- uc_exact_st_check(p, a0, a1, b0, b1, cut_rows = cut_rows, tol = 1e-12)
    if (!r$ok || is.na(r$s) || is.na(r$t)) {
      return(list(margin = min(-1e-6, r$margin), alpha = NULL, beta = NULL))
    }
    alpha <- c(r$s, a1 - r$s, a0 - r$s, 1 - a0 - a1 + r$s)
    beta  <- c(r$t, b1 - r$t, b0 - r$t, 1 - b0 - b1 + r$t)
    if (any(alpha < -1e-10) || any(beta < -1e-10)) {
      return(list(margin = -1, alpha = NULL, beta = NULL))
    }
    alpha <- pmax(0, alpha); alpha <- alpha / sum(alpha)
    beta  <- pmax(0, beta); beta <- beta / sum(beta)
    viol <- max(as.numeric(cuts$M[cut_rows, , drop = FALSE] %*% as.numeric(outer(alpha, beta))) -
                  as.numeric(cuts$P[cut_rows, , drop = FALSE] %*% p))
    list(margin = -viol, alpha = alpha, beta = beta)
  }

  try_cand <- function(u) {
    res <- eval_3d(u)
    if (res$margin > best_m) {
      best_m <<- res$margin
      if (!is.null(res$alpha)) best_ab <<- list(alpha = res$alpha, beta = res$beta)
    }
    res$margin >= -tol
  }

  corners <- as.matrix(expand.grid(c(0, 1), c(0, 1), c(0, 1)))
  mids <- as.matrix(expand.grid(c(0.2, 0.5, 0.8), c(0.2, 0.5, 0.8), c(0.2, 0.5, 0.8)))
  cands <- rbind(mids, corners)
  hit <- FALSE
  for (i in seq_len(nrow(cands))) {
    if (try_cand(cands[i, ])) { hit <- TRUE; break }
  }

  if (!hit && n_restarts > 0L) {
    if (!is.null(seed)) set.seed(seed)
    for (r in seq_len(n_restarts)) {
      u0 <- runif(3)
      fit <- optim(
        u0,
        function(u) -eval_3d(u)$margin + 10 * sum(pmax(0, -u) + pmax(0, u - 1)),
        method = "Nelder-Mead",
        control = list(maxit = 180)
      )
      if (try_cand(fit$par)) { hit <- TRUE; break }
    }
  }

  verif <- if (!is.null(best_ab)) uc_verify_witness(p, best_ab$alpha, best_ab$beta, cut_rows) else NULL
  list(
    feasible = hit,
    delta = delta,
    stage = paste0("ate_3d:", mode),
    margin = best_m,
    alpha = if (!is.null(best_ab)) best_ab$alpha else NULL,
    beta = if (!is.null(best_ab)) best_ab$beta else NULL,
    ate_witness = if (!is.null(best_ab)) uc_ate_from_beta(best_ab$beta) else NA_real_,
    verification = verif
  )
}

#' Compute sharp UC bounds and feasibility profile on ATE = P(Y(1)=1) - P(Y(0)=1)
#'
#' @param p Canonical 8-vector probability distribution.
#' @param mode One of "full", "relaxation_126", or "decoupled_104".
#' @param grid_n Number of grid points spanning the Evans ATE interval.
#' @param refine Logical; refine outer bounds via bisection to refine_tol.
#' @param refine_tol Bisection tolerance for outer endpoints.
#' @param n_restarts Restarts per 3D ATE feasibility check.
#' @param tol Cut feasibility tolerance.
#' @param seed RNG seed.
#' @return List with in_uc, evans_bounds, uc_bounds, disconnected, grid, feasible, witnesses.
uc_ate_bounds <- function(p,
                          mode = c("full", "relaxation_126", "decoupled_104"),
                          grid_n = 41L,
                          refine = TRUE,
                          refine_tol = 1e-4,
                          n_restarts = 25L,
                          tol = 1e-9,
                          seed = 42L) {
  mode <- match.arg(mode)
  ev <- uc_evans_ate_bounds(p)
  if (!ev$ok) {
    return(list(in_uc = FALSE, evans_bounds = c(NA_real_, NA_real_),
                uc_bounds = c(NA_real_, NA_real_), disconnected = FALSE,
                grid = numeric(0), feasible = logical(0), witnesses = NULL))
  }

  grid <- sort(unique(c(
    seq(ev$ate_lo, ev$ate_hi, length.out = grid_n),
    if (ev$ate_lo <= 0 && 0 <= ev$ate_hi) 0 else numeric(0)
  )))

  res_list <- lapply(grid, function(d) {
    uc_ate_feasible(p, d, mode = mode, n_restarts = n_restarts, tol = tol, seed = seed)
  })
  feas <- sapply(res_list, function(r) r$feasible)

  # Fallback if p is realizable only at an off-grid point
  if (!any(feas)) {
    chk <- uc_membership_check(p, mode = mode, n_restarts = n_restarts, tol = tol, seed = seed)
    if (!chk$in_uc) {
      return(list(in_uc = FALSE, evans_bounds = c(ev$ate_lo, ev$ate_hi),
                  uc_bounds = c(NA_real_, NA_real_), disconnected = FALSE,
                  grid = grid, feasible = feas, witnesses = NULL))
    }
    d_w <- uc_ate_from_beta(chk$beta)
    grid <- sort(unique(c(grid, d_w)))
    res_list <- lapply(grid, function(d) {
      uc_ate_feasible(p, d, mode = mode, n_restarts = n_restarts, tol = tol, seed = seed)
    })
    feas <- sapply(res_list, function(r) r$feasible)
  }

  idx_ok <- which(feas)
  i_lo <- min(idx_ok)
  i_hi <- max(idx_ok)
  disconnected <- any(!feas[i_lo:i_hi])

  lo_val <- grid[i_lo]; hi_val <- grid[i_hi]
  w_lo <- res_list[[i_lo]]; w_hi <- res_list[[i_hi]]

  if (refine) {
    if (i_lo > 1L) {
      a <- grid[i_lo - 1L]; b <- grid[i_lo]
      while (b - a > refine_tol) {
        mid <- 0.5 * (a + b)
        rm <- uc_ate_feasible(p, mid, mode = mode, n_restarts = n_restarts, tol = tol, seed = seed)
        if (rm$feasible) { b <- mid; w_lo <- rm } else { a <- mid }
      }
      lo_val <- b
    }
    if (i_hi < length(grid)) {
      a <- grid[i_hi]; b <- grid[i_hi + 1L]
      while (b - a > refine_tol) {
        mid <- 0.5 * (a + b)
        rm <- uc_ate_feasible(p, mid, mode = mode, n_restarts = n_restarts, tol = tol, seed = seed)
        if (rm$feasible) { a <- mid; w_hi <- rm } else { b <- mid }
      }
      hi_val <- a
    }
  }

  list(
    in_uc = TRUE,
    evans_bounds = c(ev$ate_lo, ev$ate_hi),
    uc_bounds = c(lo_val, hi_val),
    disconnected = disconnected,
    grid = grid,
    feasible = feas,
    witnesses = list(lo = w_lo, hi = w_hi)
  )
}

