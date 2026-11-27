# Option A Step 17: Isolate the PURE nonlinear UC boundary inside int(Evans)
# Find points strictly inside Evans (margin > 0.02) that fail UC (L1 > 0.005),
# trace rays to dM_UC (strictly inside int(Evans)), and identify the MINIMAL pinching
# set of active cuts on the smooth UC boundary!
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

# Load helpers cleanly without running Phase 1 loops:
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
  P_cut <- matrix(0, nrow = 256, ncol = 8); M_cut <- matrix(0, nrow = 256, ncol = 16)
  u0_str <- character(256); u1_str <- character(256); yz_lab <- c("00", "10", "01", "11"); row <- 0L
  for (i0 in 1:16) {
    u0 <- subsets_4[i0, ]
    for (i1 in 1:16) {
      u1 <- subsets_4[i1, ]; row <- row + 1L
      u0_str[row] <- paste(yz_lab[u0 == 1L], collapse=","); u1_str[row] <- paste(yz_lab[u1 == 1L], collapse=",")
      for (k in which(u0 == 1L)) P_cut[row, idx_xyz(0L, yz_pairs$y[k], yz_pairs$z[k])] <- 1
      for (k in which(u1 == 1L)) P_cut[row, idx_xyz(1L, yz_pairs$y[k], yz_pairs$z[k])] <- 1
      for (k0 in which(u0 == 1L)) for (k1 in which(u1 == 1L)) {
        iz <- 1L + yz_pairs$z[k0] + 2L * yz_pairs$z[k1]; iy <- 1L + yz_pairs$y[k0] + 2L * yz_pairs$y[k1]
        M_cut[row, iz + 4L * (iy - 1L)] <- 1
      }
    }
  }
  list(P = P_cut, M = M_cut, u0 = u0_str, u1 = u1_str)
}
cuts <- build_all_256_cuts()

V_mat <- t(rbind(mats$T, mats$S)); H <- scdd(makeV(d2q(V_mat)))
ineq_rows <- H$output[H$output[, 1] == "0", , drop = FALSE]
b_vec <- round(q2d(ineq_rows[, 2])); P_mat <- round(q2d(ineq_rows[, 3:10])); M_mat <- round(q2d(ineq_rows[, 11:26]))
mixed_idx <- which((apply(P_mat != 0, 1, any)) & (apply(M_mat != 0, 1, any)))
canon_P <- matrix(0, length(mixed_idx), 8); canon_M <- matrix(0, length(mixed_idx), 16)
matched_cut <- integer(length(mixed_idx))
for (k in seq_along(mixed_idx)) {
  r <- mixed_idx[k]
  for (j in 1:256) {
    dp <- cuts$P[j, ] - P_mat[r, ]; dm <- (-cuts$M[j, ]) - M_mat[r, ]
    if (length(unique(dp)) == 1L && length(unique(dm)) == 1L && (dp[1] + dm[1] == b_vec[r])) {
      matched_cut[k] <- j; canon_P[k, ] <- cuts$P[j, ]; canon_M[k, ] <- cuts$M[j, ]; break
    }
  }
}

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

evans_margin <- function(p) {
  one_xi <- function(xi) {
    p00 <- p[idx_xyz(xi, 0L, 0L)]; p01 <- p[idx_xyz(xi, 0L, 1L)]
    p10 <- p[idx_xyz(xi, 1L, 0L)]; p11 <- p[idx_xyz(xi, 1L, 1L)]
    lo <- p00 + p01; hi <- 1 - p10 - p11; if (lo > hi) return(hi - lo)
    d1 <- (1 + p00 - p11)^2 - 4 * p00; if (d1 < 0) return(d1)
    lo <- max(lo, ((1 + p00 - p11) - sqrt(d1)) / 2)
    hi <- min(hi, ((1 + p00 - p11) + sqrt(d1)) / 2)
    d2 <- (1 + p01 - p10)^2 - 4 * p01; if (d2 < 0) return(d2)
    lo <- max(lo, ((1 + p01 - p10) - sqrt(d2)) / 2)
    hi <- min(hi, ((1 + p01 - p10) + sqrt(d2)) / 2)
    hi - lo
  }
  min(one_xi(0L), one_xi(1L))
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
  list(l1 = sum(abs(mats$T %*% r_vec - p)), alpha = alpha)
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
  list(l1 = sum(abs(mats$T %*% r_vec - p)), beta = beta)
}
uc_altlp_exact <- function(p, n_rand = 30L) {
  seeds <- list(c(1,0,0,0), c(0,1,0,0), c(0,0,1,0), c(0,0,0,1),
                c(0.5,0.5,0,0), c(0.5,0,0.5,0), c(0.5,0,0,0.5),
                c(0,0.5,0.5,0), c(0,0.5,0,0.5), c(0,0,0.5,0.5), c(0.25,0.25,0.25,0.25))
  best <- list(min_l1 = Inf, alpha = NULL, beta = NULL)
  for (r in 1:(length(seeds) + n_rand)) {
    beta <- if (r <= length(seeds)) seeds[[r]] else { b <- rgamma(4, 0.25); b / sum(b) }
    prev <- Inf
    for (it in 1:50) {
      s1 <- lp_given_beta(p, beta); if (is.null(s1)) break
      alpha <- s1$alpha
      if (s1$l1 < best$min_l1) best <- list(min_l1 = s1$l1, alpha = alpha, beta = beta)
      s2 <- lp_given_alpha(p, alpha); if (is.null(s2)) break
      beta <- s2$beta
      if (s2$l1 < best$min_l1) best <- list(min_l1 = s2$l1, alpha = alpha, beta = beta)
      if (best$min_l1 <= 1e-11 || abs(prev - s2$l1) <= 1e-13) break
      prev <- s2$l1
    }
    if (best$min_l1 <= 1e-11) break
  }
  best
}

# Collect 10 strong pure-UC gap points (evans_margin > 0.02 & UC_L1 > 0.004)
set.seed(42)
strong_gaps <- list(
  anti_40_50 = c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0),
  p_diag = c(0.113468, 0.030549, 3e-06, 0, 6.3e-05, 6e-06, 0.221597, 0.634314)
)
strong_gaps$p_diag <- strong_gaps$p_diag / sum(strong_gaps$p_diag)

for (k in 1:2500) {
  if (length(strong_gaps) >= 10L) break
  p <- rgamma(8, 0.12); p <- p / sum(p)
  if (evans_margin(p) > 0.02) {
    res <- uc_altlp_exact(p, n_rand = 25L)
    if (res$min_l1 > 0.004) {
      res2 <- uc_altlp_exact(p, n_rand = 60L)
      if (res2$min_l1 > 0.004) strong_gaps[[paste0("g", k)]] <- p
    }
  }
}
cat("=== Collected", length(strong_gaps), "strong pure-UC gap points (evans_margin > 0.02, UC_L1 > 0.004) ===\n")

# For each strong gap, trace ray from p_unif = (1/8,...,1/8) to p_bdry, verify evans_margin(p_bdry) > 0,
# and check which active cuts at p_bdry pinch!
p_unif <- rep(1/8, 8)
for (nm in names(strong_gaps)) {
  p <- strong_gaps[[nm]]
  lo <- 0; hi <- 1
  for (it in 1:20) {
    mid <- 0.5 * (lo + hi)
    pm <- (1 - mid) * p_unif + mid * p
    if (uc_altlp_exact(pm, n_rand = 25L)$min_l1 <= 1e-8) lo <- mid else hi <- mid
  }
  p_bdry <- (1 - lo) * p_unif + lo * p
  em_b <- evans_margin(p_bdry)
  res_b <- uc_altlp_exact(p_bdry, n_rand = 50L)
  p_out <- (1 - min(1, lo + 0.005)) * p_unif + min(1, lo + 0.005) * p
  em_out <- evans_margin(p_out)
  res_out <- uc_altlp_exact(p_out, n_rand = 30L)
  M_vec <- as.numeric(outer(res_b$alpha, res_b$beta))
  slacks <- as.numeric(canon_P %*% p_bdry) - as.numeric(canon_M %*% M_vec)
  act <- which(abs(slacks) < 1e-5)
  act_orbs <- sort(unique(oid[act]))
  z_a <- which(res_b$alpha < 1e-5); z_b <- which(res_b$beta < 1e-5)
  cat(sprintf("%-10s | t*=%.4f | ev_bdry=%.4f | ev_out=%.4f | L1_out=%.5f | #act=%2d | act_orbs=(%s) | z_a=(%s) z_b=(%s)\n",
              nm, lo, em_b, em_out, res_out$min_l1, length(act),
              paste(act_orbs, collapse=","),
              paste(z_a, collapse=","), paste(z_b, collapse=",")))
}
