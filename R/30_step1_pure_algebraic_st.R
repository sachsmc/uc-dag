# Step 1b (pure algebraic): Exact zero-optimize() (s, t) quantifier elimination!
# By IVT, max_{s in [u, v]} (min_j U_j(s) - max_i L_i(s)) >= 0 iff:
#   (a) U(u) >= L(u), OR
#   (b) L_i(s) = U_j(s) for some root s in (u, v) where U(s) >= L(s)!
# Every L_i(s) = U_j(s) is at most QUADRATIC in s (N_i*Q_j - N_j*Q_i = 0)!
suppressPackageStartupMessages({
  library(rcdd)
})

idx_xyz <- function(x, y, z) 1L + x + 2L * y + 4L * z
rf_pairs <- data.frame(id = 1:4, b0 = c(0L, 1L, 0L, 1L), b1 = c(0L, 0L, 1L, 1L))
build_uc_matrices <- function() {
  T_mat <- matrix(0, nrow = 8, ncol = 32); S_mat <- matrix(0, nrow = 16, ncol = 32); col <- 0L
  for (iz in 1:4) for (iy in 1:4) for (x in 0:1) {
    col <- col + 1L
    z <- if (x == 0L) rf_pairs$b0[iz] else rf_pairs$b1[iz]
    y <- if (x == 0L) rf_pairs$b0[iy] else rf_pairs$b1[iy]
    T_mat[idx_xyz(x, y, z), col] <- 1; S_mat[iz + 4L * (iy - 1L), col] <- 1
  }
  list(T = T_mat, S = S_mat)
}
mats <- build_uc_matrices()
build_all_256_cuts <- function() {
  yz_pairs <- expand.grid(y = 0:1, z = 0:1)
  subsets_4 <- as.matrix(expand.grid(c(0,1), c(0,1), c(0,1), c(0,1)))
  P_cut <- matrix(0, nrow = 256, ncol = 8); M_cut <- matrix(0, nrow = 256, ncol = 16); row <- 0L
  for (i0 in 1:16) {
    u0 <- subsets_4[i0, ]
    for (i1 in 1:16) {
      u1 <- subsets_4[i1, ]; row <- row + 1L
      for (k in which(u0 == 1L)) P_cut[row, idx_xyz(0L, yz_pairs$y[k], yz_pairs$z[k])] <- 1
      for (k in which(u1 == 1L)) P_cut[row, idx_xyz(1L, yz_pairs$y[k], yz_pairs$z[k])] <- 1
      for (k0 in which(u0 == 1L)) for (k1 in which(u1 == 1L)) {
        iz <- 1L + yz_pairs$z[k0] + 2L * yz_pairs$z[k1]; iy <- 1L + yz_pairs$y[k0] + 2L * yz_pairs$y[k1]
        M_cut[row, iz + 4L * (iy - 1L)] <- 1
      }
    }
  }
  list(P = P_cut, M = M_cut)
}
cuts <- build_all_256_cuts()
V_mat <- t(rbind(mats$T, mats$S)); H <- scdd(makeV(d2q(V_mat)))
ineq_rows <- H$output[H$output[, 1] == "0", , drop = FALSE]
b_vec <- round(q2d(ineq_rows[, 2])); P_mat <- round(q2d(ineq_rows[, 3:10])); M_mat <- round(q2d(ineq_rows[, 11:26]))
mixed_idx <- which((apply(P_mat != 0, 1, any)) & (apply(M_mat != 0, 1, any)))
canon_P <- matrix(0, length(mixed_idx), 8); canon_M <- matrix(0, length(mixed_idx), 16)
for (k in seq_along(mixed_idx)) {
  r <- mixed_idx[k]
  for (j in 1:256) {
    dp <- cuts$P[j, ] - P_mat[r, ]; dm <- (-cuts$M[j, ]) - M_mat[r, ]
    if (length(unique(dp)) == 1L && length(unique(dm)) == 1L && (dp[1] + dm[1] == b_vec[r])) {
      canon_P[k, ] <- cuts$P[j, ]; canon_M[k, ] <- cuts$M[j, ]; break
    }
  }
}

v_st <- c(1, -1, -1, 1)

# Pure algebraic quadratic root finder for (n0 + n1*s)/(q0 + q1*s) = (m0 + m1*s)/(r0 + r1*s):
# i.e. (n1*r1 - m1*q1)*s^2 + (n0*r1 + n1*r0 - m0*q1 - m1*q0)*s + (n0*r0 - m0*q0) = 0
solve_quad_vec <- function(a, b, c) {
  # Vectorized over same-length a, b, c; returns all real roots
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

exact_st_algebraic <- function(p, a0, a1, b0, b1, cut_rows = seq_len(nrow(canon_P)), tol = 1e-10) {
  s_lo <- max(0, a0 + a1 - 1); s_hi <- min(a0, a1)
  t_lo0 <- max(0, b0 + b1 - 1); t_hi0 <- min(b0, b1)
  if (s_lo > s_hi + tol || t_lo0 > t_hi0 + tol) return(list(ok = FALSE, margin = -1, s = NA_real_))

  M_sub <- canon_M[cut_rows, , drop = FALSE]
  lhs_p <- as.numeric(canon_P[cut_rows, , drop = FALSE] %*% p)
  alpha0 <- c(0, a1, a0, 1 - a0 - a1); beta0 <- c(0, b1, b0, 1 - b0 - b1)

  A0 <- as.numeric(M_sub %*% as.numeric(outer(alpha0, beta0)))
  B0 <- as.numeric(M_sub %*% as.numeric(outer(v_st, beta0)))
  C0 <- as.numeric(M_sub %*% as.numeric(outer(alpha0, v_st)))
  D0 <- as.numeric(M_sub %*% as.numeric(outer(v_st, v_st)))

  # N_k(s) = n0 + n1*s, Q_k(s) = q0 + q1*s where cut k is Q_k(s) * t <= N_k(s)
  n0 <- lhs_p - A0; n1 <- -B0
  q0 <- C0; q1 <- D0

  # Pure s constraints (q0 == 0 & q1 == 0):
  pure_s <- which(abs(q0) < 1e-13 & abs(q1) < 1e-13)
  pure_m <- Inf
  for (k in pure_s) {
    if (abs(n1[k]) < 1e-13) {
      pure_m <- min(pure_m, n0[k])
      if (n0[k] < -tol) return(list(ok = FALSE, margin = n0[k], s = NA_real_))
    } else if (-n1[k] > 0) {
      s_hi <- min(s_hi, -n0[k] / n1[k])
    } else {
      s_lo <- max(s_lo, -n0[k] / n1[k])
    }
  }
  if (s_lo > s_hi + tol) return(list(ok = FALSE, margin = s_hi - s_lo, s = NA_real_))

  # Helper to evaluate exact margin at a candidate s:
  eval_at_s <- function(s) {
    sl <- q0 + q1 * s
    num <- n0 + n1 * s
    t_lo <- t_lo0; t_hi <- t_hi0; zm <- pure_m
    zero_idx <- abs(sl) < 1e-13
    if (any(zero_idx)) zm <- min(zm, num[zero_idx])
    up_idx <- sl > 1e-13
    if (any(up_idx)) t_hi <- min(t_hi, num[up_idx] / sl[up_idx])
    lo_idx <- sl < -1e-13
    if (any(lo_idx)) t_lo <- max(t_lo, num[lo_idx] / sl[lo_idx])
    min(zm, t_hi - t_lo)
  }

  # Collect ALL denominator breakpoints inside [s_lo, s_hi]
  nz_D <- which(abs(q1) > 1e-13)
  den_pts <- c(s_lo, s_hi)
  if (length(nz_D) > 0) {
    rr <- -q0[nz_D] / q1[nz_D]
    den_pts <- c(den_pts, rr[rr > s_lo & rr < s_hi])
  }
  den_pts <- sort(unique(round(den_pts, 13)))

  best_m <- -Inf; best_s <- NA_real_
  for (s in den_pts) {
    m <- eval_at_s(s); if (m > best_m) { best_m <- m; best_s <- s }
    if (best_m >= -tol) return(list(ok = TRUE, margin = best_m, s = best_s))
  }

  # On each sub-interval (u, v), find exact pairwise intersections L_i(s) = U_j(s)!
  for (idx in seq_len(length(den_pts) - 1L)) {
    u <- den_pts[idx]; v <- den_pts[idx + 1L]
    if (v - u < 1e-13) next
    s_mid <- 0.5 * (u + v)
    m_mid <- eval_at_s(s_mid)
    if (m_mid > best_m) { best_m <- m_mid; best_s <- s_mid }
    if (best_m >= -tol) return(list(ok = TRUE, margin = best_m, s = best_s))

    sl_mid <- q0 + q1 * s_mid
    U_idx <- which(sl_mid > 1e-13)
    L_idx <- which(sl_mid < -1e-13)

    # Constant t_hi0, t_lo0 represented as (t_hi0, 0) / (1, 0):
    U_n0 <- c(n0[U_idx], t_hi0); U_n1 <- c(n1[U_idx], 0); U_q0 <- c(q0[U_idx], 1); U_q1 <- c(q1[U_idx], 0)
    L_n0 <- c(n0[L_idx], t_lo0); L_n1 <- c(n1[L_idx], 0); L_q0 <- c(q0[L_idx], 1); L_q1 <- c(q1[L_idx], 0)

    # Vectorize all |L| * |U| pairs!
    nu <- length(U_n0); nl <- length(L_n0)
    ii <- rep(seq_len(nl), each = nu); jj <- rep(seq_len(nu), times = nl)
    ca <- L_n1[ii] * U_q1[jj] - U_n1[jj] * L_q1[ii]
    cb <- L_n0[ii] * U_q1[jj] + L_n1[ii] * U_q0[jj] - U_n0[jj] * L_q1[ii] - U_n1[jj] * L_q0[ii]
    cc <- L_n0[ii] * U_q0[jj] - U_n0[jj] * L_q0[ii]
    cand_s <- solve_quad_vec(ca, cb, cc)
    cand_s <- cand_s[cand_s > u & cand_s < v]
    for (s in cand_s) {
      m <- eval_at_s(s); if (m > best_m) { best_m <- m; best_s <- s }
      if (best_m >= -tol) return(list(ok = TRUE, margin = best_m, s = best_s))
    }
  }
  list(ok = (best_m >= -tol), margin = best_m, s = best_s)
}

p4545 <- c(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
p4050 <- c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
p_unif <- rep(1/8, 8)
t0 <- proc.time()
r1 <- exact_st_algebraic(p4545, 0.9, 0.1, 0.5, 0.5)
r2 <- exact_st_algebraic(p4050, 0.9, 0.1, 5/9, 5/9)
r3 <- exact_st_algebraic(p_unif, 0.5, 0.5, 0.5, 0.5)
cat(sprintf("Pure algebraic (s,t) elimination (3 calls in %.3fs):\n", (proc.time()-t0)[3]))
cat(sprintf("  anti_45_45 (0.9, 0.1, 0.5, 0.5): ok=%s, margin=%.3e, s=%.5f\n", r1$ok, r1$margin, r1$s))
cat(sprintf("  anti_40_50 (0.9, 0.1, 5/9, 5/9): ok=%s, margin=%.3e, s=%.5f\n", r2$ok, r2$margin, r2$s))
cat(sprintf("  uniform    (0.5, 0.5, 0.5, 0.5): ok=%s, margin=%.3e, s=%.5f\n", r3$ok, r3$margin, r3$s))
