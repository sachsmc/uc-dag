# Option A Step 15 (fast standalone, no slow Phase-1 loops):
# 1) Verify exact algebraic identity on the 4-cell anti-diagonal face {010, 001, 110, 101}
# 2) Check boundary active orbits & zero supports of (alpha, beta) on all gap witnesses
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

idx_xyz <- function(x, y, z) 1L + x + 2L * y + 4L * z
rf_pairs <- data.frame(id = 1:4, b0 = c(0L, 1L, 0L, 1L), b1 = c(0L, 0L, 1L, 1L))

build_uc_matrices <- function() {
  T_mat <- matrix(0, nrow = 8, ncol = 32)
  S_mat <- matrix(0, nrow = 16, ncol = 32)
  col <- 0L
  for (iz in 1:4) for (iy in 1:4) for (x in 0:1) {
    col <- col + 1L
    z <- if (x == 0L) rf_pairs$b0[iz] else rf_pairs$b1[iz]
    y <- if (x == 0L) rf_pairs$b0[iy] else rf_pairs$b1[iy]
    T_mat[idx_xyz(x, y, z), col] <- 1
    S_mat[iz + 4L * (iy - 1L), col] <- 1
  }
  list(T = T_mat, S = S_mat)
}
mats <- build_uc_matrices()

build_all_256_cuts <- function() {
  yz_pairs <- expand.grid(y = 0:1, z = 0:1)
  subsets_4 <- as.matrix(expand.grid(c(0,1), c(0,1), c(0,1), c(0,1)))
  P_cut <- matrix(0, nrow = 256, ncol = 8)
  M_cut <- matrix(0, nrow = 256, ncol = 16)
  row <- 0L
  for (i0 in 1:16) {
    u0 <- subsets_4[i0, ]
    for (i1 in 1:16) {
      u1 <- subsets_4[i1, ]
      row <- row + 1L
      for (k in which(u0 == 1L)) P_cut[row, idx_xyz(0L, yz_pairs$y[k], yz_pairs$z[k])] <- 1
      for (k in which(u1 == 1L)) P_cut[row, idx_xyz(1L, yz_pairs$y[k], yz_pairs$z[k])] <- 1
      for (k0 in which(u0 == 1L)) for (k1 in which(u1 == 1L)) {
        iz <- 1L + yz_pairs$z[k0] + 2L * yz_pairs$z[k1]
        iy <- 1L + yz_pairs$y[k0] + 2L * yz_pairs$y[k1]
        M_cut[row, iz + 4L * (iy - 1L)] <- 1
      }
    }
  }
  list(P = P_cut, M = M_cut)
}
cuts <- build_all_256_cuts()

V_mat <- t(rbind(mats$T, mats$S))
H <- scdd(makeV(d2q(V_mat)))
ineq_rows <- H$output[H$output[, 1] == "0", , drop = FALSE]
b_vec <- round(q2d(ineq_rows[, 2]))
P_mat <- round(q2d(ineq_rows[, 3:10]))
M_mat <- round(q2d(ineq_rows[, 11:26]))
mixed_idx <- which((apply(P_mat != 0, 1, any)) & (apply(M_mat != 0, 1, any)))
canon_P <- matrix(0, length(mixed_idx), 8)
canon_M <- matrix(0, length(mixed_idx), 16)
for (k in seq_along(mixed_idx)) {
  r <- mixed_idx[k]
  for (j in 1:256) {
    dp <- cuts$P[j, ] - P_mat[r, ]
    dm <- (-cuts$M[j, ]) - M_mat[r, ]
    if (length(unique(dp)) == 1L && length(unique(dm)) == 1L && (dp[1] + dm[1] == b_vec[r])) {
      canon_P[k, ] <- cuts$P[j, ]; canon_M[k, ] <- cuts$M[j, ]; break
    }
  }
}

# Symmetries & orbits:
perm_p_from_xyz <- function(fx, fy, fz, swap_yz) {
  p <- integer(8)
  for (x in 0:1) for (y in 0:1) for (z in 0:1) {
    nx <- if (fx) 1L - x else x; ny <- if (fy) 1L - y else y; nz <- if (fz) 1L - z else z
    if (swap_yz) { tmp <- ny; ny <- nz; nz <- tmp }
    p[idx_xyz(x, y, z)] <- idx_xyz(nx, ny, nz)
  }; p
}
perm_rf <- function(fx, flip_val) {
  p <- integer(4)
  for (i in 1:4) {
    b0 <- rf_pairs$b0[i]; b1 <- rf_pairs$b1[i]
    if (fx) { tmp <- b0; b0 <- b1; b1 <- tmp }
    if (flip_val) { b0 <- 1L - b0; b1 <- 1L - b1 }
    p[i] <- 1L + b0 + 2L * b1
  }; p
}
perm_M_from <- function(fx, fy, fz, swap_yz) {
  pz <- perm_rf(fx, fz); py <- perm_rf(fx, fy); p <- integer(16)
  for (i in 1:4) for (j in 1:4) {
    ni <- if (swap_yz) py[j] else pz[i]; nj <- if (swap_yz) pz[i] else py[j]
    p[i + 4L * (j - 1L)] <- ni + 4L * (nj - 1L)
  }; p
}
sym_perms <- list()
for (fx in c(F,T)) for (fy in c(F,T)) for (fz in c(F,T)) for (sw in c(F,T))
  sym_perms[[length(sym_perms) + 1L]] <- list(pp = perm_p_from_xyz(fx, fy, fz, sw), pm = perm_M_from(fx, fy, fz, sw))
keys_canon <- sapply(1:nrow(canon_P), function(k) paste(c(canon_P[k, ], canon_M[k, ]), collapse = ","))
oid <- integer(nrow(canon_P)); orbs <- list()
for (k in 1:nrow(canon_P)) {
  if (oid[k] != 0L) next
  mems <- sort(unique(na.omit(sapply(sym_perms, function(g)
    match(paste(c(canon_P[k, ][order(g$pp)], canon_M[k, ][order(g$pm)]), collapse = ","), keys_canon)))))
  oid[mems] <- length(orbs) + 1L; orbs[[length(orbs) + 1L]] <- mems
}

lp_given_beta <- function(p, beta) {
  B <- matrix(0, nrow = 16, ncol = 4)
  for (iz in 1:4) for (iy in 1:4) B[iz + 4L * (iy - 1L), iz] <- beta[iy]
  A1 <- cbind(mats$T, matrix(0, 8, 4), diag(8), -diag(8))
  A2 <- cbind(mats$S, -B, matrix(0, 16, 16))
  A3 <- matrix(c(rep(0, 32), rep(1, 4), rep(0, 16)), nrow = 1)
  res <- lp("min", c(rep(0, 36), rep(1, 16)), rbind(A1, A2, A3), rep("=", 25), c(p, rep(0, 16), 1))
  if (res$status != 0L) return(NULL)
  alpha <- res$solution[33:36]; r_vec <- res$solution[1:32]
  if (abs(sum(alpha) - 1) > 1e-7) return(NULL)
  list(l1 = sum(abs(mats$T %*% r_vec - p)), alpha = alpha, r = r_vec)
}
lp_given_alpha <- function(p, alpha) {
  A <- matrix(0, nrow = 16, ncol = 4)
  for (iz in 1:4) for (iy in 1:4) A[iz + 4L * (iy - 1L), iy] <- alpha[iz]
  A1 <- cbind(mats$T, matrix(0, 8, 4), diag(8), -diag(8))
  A2 <- cbind(mats$S, -A, matrix(0, 16, 16))
  A3 <- matrix(c(rep(0, 32), rep(1, 4), rep(0, 16)), nrow = 1)
  res <- lp("min", c(rep(0, 36), rep(1, 16)), rbind(A1, A2, A3), rep("=", 25), c(p, rep(0, 16), 1))
  if (res$status != 0L) return(NULL)
  beta <- res$solution[33:36]; r_vec <- res$solution[1:32]
  if (abs(sum(beta) - 1) > 1e-7) return(NULL)
  list(l1 = sum(abs(mats$T %*% r_vec - p)), beta = beta, r = r_vec)
}
uc_altlp_exact <- function(p, n_rand = 40L) {
  seeds <- list(c(1,0,0,0), c(0,1,0,0), c(0,0,1,0), c(0,0,0,1),
                c(0.5,0.5,0,0), c(0.5,0,0.5,0), c(0.5,0,0,0.5),
                c(0,0.5,0.5,0), c(0,0.5,0,0.5), c(0,0,0.5,0.5), c(0.25,0.25,0.25,0.25))
  best <- list(min_l1 = Inf, alpha = NULL, beta = NULL, r = NULL)
  for (r in 1:(length(seeds) + n_rand)) {
    beta <- if (r <= length(seeds)) seeds[[r]] else { b <- rgamma(4, 0.25); b / sum(b) }
    prev <- Inf
    for (it in 1:50) {
      s1 <- lp_given_beta(p, beta); if (is.null(s1)) break
      alpha <- s1$alpha
      if (s1$l1 < best$min_l1) best <- list(min_l1 = s1$l1, alpha = alpha, beta = beta, r = s1$r)
      s2 <- lp_given_alpha(p, alpha); if (is.null(s2)) break
      beta <- s2$beta
      if (s2$l1 < best$min_l1) best <- list(min_l1 = s2$l1, alpha = alpha, beta = beta, r = s2$r)
      if (best$min_l1 <= 1e-11 || abs(prev - s2$l1) <= 1e-13) break
      prev <- s2$l1
    }
    if (best$min_l1 <= 1e-11) break
  }
  best
}

# PART 1: Exact test of a*b = c*d on the 4-cell anti-diagonal face {010, 001, 110, 101}
cat("=== PART 1: Testing exact identity a*b = c*d on {010, 001, 110, 101} ===\n")
test_bc <- list(c(0.05, 0.05), c(0.05, 0.10), c(0.02, 0.08), c(0.10, 0.20), c(0.15, 0.15), c(0.03, 0.12))
for (bc in test_bc) {
  b <- bc[1]; c_val <- bc[2]; rem <- 1 - b - c_val
  a_pred <- rem * c_val / (b + c_val)
  d_pred <- rem * b / (b + c_val)
  p_pred <- c(0, 0, a_pred, c_val, b, d_pred, 0, 0)
  res_p <- uc_altlp_exact(p_pred, n_rand = 40L)
  # Check small perturbation +-0.02 around a_pred!
  res_lo <- uc_altlp_exact(c(0, 0, a_pred - 0.02, c_val, b, d_pred + 0.02, 0, 0), n_rand = 30L)
  res_hi <- uc_altlp_exact(c(0, 0, a_pred + 0.02, c_val, b, d_pred - 0.02, 0, 0), n_rand = 30L)
  cat(sprintf("b=%.2f, c=%.2f | a_pred=%.5f, d_pred=%.5f | L1(pred)=%.2e | L1(-0.02)=%.6f | L1(+0.02)=%.6f\n",
              b, c_val, a_pred, d_pred, res_p$min_l1, res_lo$min_l1, res_hi$min_l1))
  cat(sprintf("   witness alpha=(%s) | beta=(%s)\n",
              paste(round(res_p$alpha, 5), collapse=","),
              paste(round(res_p$beta, 5), collapse=",")))
}

# PART 2: Boundary active-orbit & zero-support audit
cat("\n=== PART 2: Boundary active-orbit & zero-support audit ===\n")
p_unif <- rep(1/8, 8)
gap_list <- list(
  anti_40_50 = c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0),
  p_diag = c(0.113468, 0.030549, 3e-06, 0, 6.3e-05, 6e-06, 0.221597, 0.634314),
  m1 = c(0, 0, 0.7046, 0.001, 0.0023, 0.2896, 0.0012, 0.0012),
  m2 = c(1e-04, 0, 0, 0.0297, 0.0013, 4e-04, 0.9684, 1e-04),
  m3 = c(0.0068, 4e-04, 3e-04, 0, 0.0346, 0, 0, 0.9578)
)
for (nm in names(gap_list)) {
  p <- gap_list[[nm]]; p <- p / sum(p)
  lo <- 0; hi <- 1
  for (it in 1:18) {
    mid <- 0.5 * (lo + hi)
    pm <- (1 - mid) * p_unif + mid * p
    if (uc_altlp_exact(pm, n_rand = 25L)$min_l1 <= 1e-8) lo <- mid else hi <- mid
  }
  p_bdry <- (1 - lo) * p_unif + lo * p
  res <- uc_altlp_exact(p_bdry, n_rand = 50L)
  M_vec <- as.numeric(outer(res$alpha, res$beta))
  slacks <- as.numeric(canon_P %*% p_bdry) - as.numeric(canon_M %*% M_vec)
  active_orbs <- sort(unique(oid[abs(slacks) < 1e-5]))
  cat(sprintf("%-10s -> t*=%.5f | L1=%.2e | alpha=(%s) | beta=(%s) | active_orbs=(%s)\n",
              nm, lo, res$min_l1,
              paste(round(res$alpha, 4), collapse=","),
              paste(round(res$beta, 4), collapse=","),
              paste(active_orbs, collapse=",")))
}
