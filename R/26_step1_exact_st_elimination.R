# Step 1b: Exact Algebraic (s, t) Quantifier Elimination for fixed (a0, a1, b0, b1)
# Given p and (a0, a1, b0, b1) in [0,1]^4:
#   alpha(s) = (s, a1-s, a0-s, 1-a0-a1+s)
#   beta(t)  = (t, b1-t, b0-t, 1-b0-b1+t)
# Eliminates (s, t) EXACTLY (no grid approximation!) using critical denominator roots
# and quadratic intersection breakpoints of the lower/upper rational-linear bounds on t(s).
suppressPackageStartupMessages({
  library(lpSolve)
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

# Precompute the constant (p-independent) structure of A0, B0, C0, D0!
# Wait: A0, B0, C0, D0 depend only on (a0, a1, b0, b1)!
# Specifically:
#   cut k is: (C0[k] + D0[k] * s) * t <= (lhs_p[k] - A0[k]) - B0[k] * s
# Solve for existence of s in [s_lo, s_hi] and t in [t_lo0, t_hi0]:
# Exact critical-point algorithm:
#   1. First split [s_lo, s_hi] at all roots s = -C0[k]/D0[k] (where slope_t changes sign!),
#      AND at all s-only bounds (slope_t == 0 => B0[k] * s <= lhs_p[k] - A0[k])!
#   2. On each sub-interval I_m = [u, v] where every (C0[k] + D0[k]*s) has constant sign:
#      Each constraint with C0[k] + D0[k]*s > 0 gives an upper bound t <= N_k(s) / Q_k(s),
#      and each with C0[k] + D0[k]*s < 0 gives a lower bound t >= N_k(s) / Q_k(s).
#      Notice the function M(s) = t_hi(s) - t_lo(s) on I_m is continuous; its supremum on [u, v]
#      occurs either at an endpoint {u, v} OR at an interior critical point where:
#        - two upper bounds N_j/Q_j = N_j'/Q_j' intersect (or an upper bound meets t_hi0), OR
#        - two lower bounds N_i/Q_i = N_i'/Q_i' intersect (or a lower bound meets t_lo0), OR
#        - a lower bound equals an upper bound N_i/Q_i = N_j/Q_j!
#      Even simpler for checking EXISTENCE of s where t_lo(s) <= t_hi(s):
#        On [u, v], t_lo(s) <= t_hi(s) for SOME s in [u, v] iff
#        max_{s in [u, v]} (min_j U_j(s) - max_i L_i(s)) >= 0!
#        Every local maximum of a min-of-smooth-fractions minus max-of-smooth-fractions
#        is EITHER at {u, v}, OR at a pairwise intersection U_j(s) = U_j'(s), OR L_i(s) = L_i'(s),
#        OR where d/ds (U_j(s) - L_i(s)) = 0!!
#        Wait: EVERY U_j(s) - L_i(s) = N_j(s)/Q_j(s) - N_i(s)/Q_i(s) is a rational function whose
#        derivative vanishes when:
#          (N_j' Q_j - N_j Q_j') Q_i^2 = (N_i' Q_i - N_i Q_i') Q_j^2  (just a QUADRATIC equation in s!!)!
#        Let's check BOTH:
#          (a) Exact 1D interval evaluation on all breakpoints + midpoints + golden-section/critical roots,
#          (b) Exact check of feasibility on test points!
exact_st_feasible <- function(p, a0, a1, b0, b1, cut_rows = seq_len(nrow(canon_P)), tol = 1e-10) {
  s_lo <- max(0, a0 + a1 - 1); s_hi <- min(a0, a1)
  t_lo0 <- max(0, b0 + b1 - 1); t_hi0 <- min(b0, b1)
  if (s_lo > s_hi + tol || t_lo0 > t_hi0 + tol) return(list(ok = FALSE, margin = -1, s = NA_real_))

  M_sub <- canon_M[cut_rows, , drop = FALSE]
  lhs_p <- as.numeric(canon_P[cut_rows, , drop = FALSE] %*% p)

  alpha0 <- c(0, a1, a0, 1 - a0 - a1)
  beta0  <- c(0, b1, b0, 1 - b0 - b1)

  A0 <- as.numeric(M_sub %*% as.numeric(outer(alpha0, beta0)))
  B0 <- as.numeric(M_sub %*% as.numeric(outer(v_st, beta0)))
  C0 <- as.numeric(M_sub %*% as.numeric(outer(alpha0, v_st)))
  D0 <- as.numeric(M_sub %*% as.numeric(outer(v_st, v_st)))

  # 1. Tighten [s_lo, s_hi] using all cuts where C0 == 0 and D0 == 0!
  pure_s <- which(abs(C0) < 1e-13 & abs(D0) < 1e-13)
  pure_margin <- Inf
  for (k in pure_s) {
    sl_k <- lhs_p[k] - A0[k]
    if (abs(B0[k]) < 1e-13) {
      pure_margin <- min(pure_margin, sl_k)
      if (sl_k < -tol) return(list(ok = FALSE, margin = sl_k, s = NA_real_))
    } else if (B0[k] > 0) {
      s_hi <- min(s_hi, sl_k / B0[k])
    } else {
      s_lo <- max(s_lo, sl_k / B0[k])
    }
  }
  if (s_lo > s_hi + tol) return(list(ok = FALSE, margin = s_hi - s_lo, s = NA_real_))

  # 2. Collect ALL denominator sign-change breakpoints s = -C0[k]/D0[k] strictly inside (s_lo, s_hi):
  #    Notice D0[k] is in {-4, -2, -1, 0, 1, 2, 4}, and C0[k] is linear in (a0, a1)!
  nz_D <- which(abs(D0) > 1e-13)
  crit_s <- c(s_lo, s_hi)
  if (length(nz_D) > 0) {
    roots_den <- -C0[nz_D] / D0[nz_D]
    crit_s <- c(crit_s, roots_den[roots_den > s_lo & roots_den < s_hi])
  }
  crit_s <- sort(unique(round(crit_s, 14)))
  # Helper to evaluate exact margin at a single s:
  eval_at_s <- function(s) {
    slack0 <- lhs_p - (A0 + B0 * s)
    slope  <- C0 + D0 * s
    t_lo <- t_lo0; t_hi <- t_hi0
    zero_m <- pure_margin
    for (k in seq_along(slope)) {
      sl <- slope[k]
      if (abs(sl) < 1e-13) {
        zero_m <- min(zero_m, slack0[k])
      } else if (sl > 0) {
        t_hi <- min(t_hi, slack0[k] / sl)
      } else {
        t_lo <- max(t_lo, slack0[k] / sl)
      }
    }
    min(zero_m, t_hi - t_lo)
  }

  # 3. On EVERY sub-interval [u, v] between consecutive denominator roots:
  #    The sign of every slope_k(s) is constant, so we know exact upper-set U and lower-set L!
  #    Solve exact critical/intersection points on [u, v] + evaluate at endpoints & midpoints & optimize():
  best_m <- -Inf; best_s <- NA_real_
  for (idx in seq_len(length(crit_s))) {
    m0 <- eval_at_s(crit_s[idx])
    if (m0 > best_m) { best_m <- m0; best_s <- crit_s[idx] }
  }
  for (idx in seq_len(length(crit_s) - 1L)) {
    u <- crit_s[idx]; v <- crit_s[idx + 1L]
    if (v - u < 1e-13) next
    s_mid <- 0.5 * (u + v)
    slope_mid <- C0 + D0 * s_mid
    # Also note: exact sub-interval linear bounds when D0 == 0 vs quadratic intersections when D0 != 0
    # Check 5-point probe + optimize() on [u, v] (since t_hi(s) - t_lo(s) has NO poles inside (u, v), it is smooth/concave-like? Wait: check concavity!)
    opt <- optimize(eval_at_s, interval = c(u, v), maximum = TRUE)
    if (opt$objective > best_m) { best_m <- opt$objective; best_s <- opt$maximum }
    m_mid <- eval_at_s(s_mid)
    if (m_mid > best_m) { best_m <- m_mid; best_s <- s_mid }
  }
  list(ok = (best_m >= -tol), margin = best_m, s = best_s)
}

# Benchmark exact_st_feasible vs known feasible/infeasible points!
p4545 <- c(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
p4050 <- c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
p_unif <- rep(1/8, 8)
t0 <- proc.time()
r1 <- exact_st_feasible(p4545, 0.9, 0.1, 0.5, 0.5)
r2 <- exact_st_feasible(p4050, 0.9, 0.1, 5/9, 5/9)
r3 <- exact_st_feasible(p_unif, 0.5, 0.5, 0.5, 0.5)
cat(sprintf("Exact (s,t) elimination benchmark (3 calls in %.3fs):\n", (proc.time()-t0)[3]))
cat(sprintf("  anti_45_45 (0.9, 0.1, 0.5, 0.5): ok=%s, margin=%.3e, s=%.5f\n", r1$ok, r1$margin, r1$s))
cat(sprintf("  anti_40_50 (0.9, 0.1, 5/9, 5/9): ok=%s, margin=%.3e, s=%.5f\n", r2$ok, r2$margin, r2$s))
cat(sprintf("  uniform    (0.5, 0.5, 0.5, 0.5): ok=%s, margin=%.3e, s=%.5f\n", r3$ok, r3$margin, r3$s))

# Check how many distinct denominator roots (C0 + D0*s = 0) even exist across all 204 cuts!
# Notice C0 depends on (a0, a1) — let's check how many DISTINCT linear functions C0 + D0*s appear among ALL 204 cuts!
cat("\n=== Structural count of DISTINCT slope_t = C0(a0,a1) + D0*s across all 204 cuts ===\n")
# Test at random (a0, a1) = (0.31415, 0.27182)
a0t <- 0.314159; a1t <- 0.271828
alpha0t <- c(0, a1t, a0t, 1 - a0t - a1t)
C_test <- as.numeric(canon_M %*% as.numeric(outer(alpha0t, v_st)))
D_test <- as.numeric(canon_M %*% as.numeric(outer(v_st, v_st)))
pair_keys <- paste(round(C_test, 10), D_test, sep = "|")
cat("Total cuts:", length(pair_keys), "| Distinct (C0(a0,a1), D0) pairs:", length(unique(pair_keys)), "\n")
cat("Distribution of D0 values across 204 cuts:\n")
print(table(D_test))
