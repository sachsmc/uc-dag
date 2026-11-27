# Option A Step 22: Heavy global confirmation of the extracted IIS witnesses
# (anti_40_50 5-cut IIS, p_diag 5-cut IIS, d175 6-cut IIS, d40 12-cut IIS)
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

# Load definitions cleanly from R/22? No, R/22 runs at bottom; copy core functions cleanly:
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

lp_cuts_given_beta <- function(p, beta, cut_rows) {
  B_beta <- matrix(0, nrow = 16, ncol = 4)
  for (i in 1:4) for (j in 1:4) B_beta[i + 4L * (j - 1L), i] <- beta[j]
  A_sub <- canon_M[cut_rows, , drop = FALSE] %*% B_beta
  rhs_sub <- as.numeric(canon_P[cut_rows, , drop = FALSE] %*% p)
  con <- rbind(cbind(A_sub, -1), c(rep(1, 4), 0))
  res <- lp("min", c(0, 0, 0, 0, 1), con, c(rep("<=", length(cut_rows)), "="), c(rhs_sub, 1))
  if (res$status != 0L) return(NULL)
  alpha <- res$solution[1:4]
  if (abs(sum(alpha) - 1) > 1e-7) return(NULL)
  list(viol = max(as.numeric(canon_M[cut_rows, , drop = FALSE] %*% as.numeric(outer(alpha, beta))) - rhs_sub), alpha = alpha)
}
lp_cuts_given_alpha <- function(p, alpha, cut_rows) {
  A_alpha <- matrix(0, nrow = 16, ncol = 4)
  for (i in 1:4) for (j in 1:4) A_alpha[i + 4L * (j - 1L), j] <- alpha[i]
  A_sub <- canon_M[cut_rows, , drop = FALSE] %*% A_alpha
  rhs_sub <- as.numeric(canon_P[cut_rows, , drop = FALSE] %*% p)
  con <- rbind(cbind(A_sub, -1), c(rep(1, 4), 0))
  res <- lp("min", c(0, 0, 0, 0, 1), con, c(rep("<=", length(cut_rows)), "="), c(rhs_sub, 1))
  if (res$status != 0L) return(NULL)
  beta <- res$solution[1:4]
  if (abs(sum(beta) - 1) > 1e-7) return(NULL)
  list(viol = max(as.numeric(canon_M[cut_rows, , drop = FALSE] %*% as.numeric(outer(alpha, beta))) - rhs_sub), beta = beta)
}

heavy_check_iis <- function(p, cut_rows, label) {
  seeds <- list(c(1,0,0,0), c(0,1,0,0), c(0,0,1,0), c(0,0,0,1),
                c(0.5,0.5,0,0), c(0.5,0,0.5,0), c(0.5,0,0,0.5),
                c(0,0.5,0.5,0), c(0,0.5,0,0.5), c(0,0,0.5,0.5), c(0.25,0.25,0.25,0.25))
  best_v <- Inf; best_ab <- NULL
  for (r in 1:(length(seeds) + 150L)) {
    beta <- if (r <= length(seeds)) seeds[[r]] else { b <- rgamma(4, 0.25); b / sum(b) }
    prev <- Inf
    for (it in 1:50) {
      s1 <- lp_cuts_given_beta(p, beta, cut_rows); if (is.null(s1)) break
      alpha <- s1$alpha; if (s1$viol < best_v) { best_v <- s1$viol; best_ab <- list(alpha=alpha, beta=beta) }
      s2 <- lp_cuts_given_alpha(p, alpha, cut_rows); if (is.null(s2)) break
      beta <- s2$beta; if (s2$viol < best_v) { best_v <- s2$viol; best_ab <- list(alpha=alpha, beta=beta) }
      if (best_v <= 1e-10 || abs(prev - s2$viol) <= 1e-12) break
      prev <- s2$viol
    }
    if (best_v <= 1e-10) break
  }
  M_sub <- canon_M[cut_rows, , drop = FALSE]
  lhs_p <- as.numeric(canon_P[cut_rows, , drop = FALSE] %*% p)
  obj6 <- function(par) {
    a <- exp(c(0, par[1:3]) - max(c(0, par[1:3]))); a <- a / sum(a)
    b <- exp(c(0, par[4:6]) - max(c(0, par[4:6]))); b <- b / sum(b)
    max(as.numeric(M_sub %*% as.numeric(outer(a, b))) - lhs_p)
  }
  for (r in 1:40) {
    par0 <- if (r == 1 && !is.null(best_ab)) {
      a <- pmax(1e-4, best_ab$alpha); b <- pmax(1e-4, best_ab$beta)
      c(log(a[2:4]/a[1]), log(b[2:4]/b[1]))
    } else rnorm(6, 0, 2.5)
    fit <- optim(par0, obj6, method = "Nelder-Mead", control = list(maxit = 1000))
    if (fit$value < best_v) best_v <- fit$value
  }
  # Also check leave-one-cut-out minimality!
  n_drop_feas <- 0L
  for (i in seq_along(cut_rows)) {
    sub <- cut_rows[-i]
    v_sub <- Inf
    for (r in 1:(length(seeds) + 40L)) {
      beta <- if (r <= length(seeds)) seeds[[r]] else { b <- rgamma(4, 0.25); b / sum(b) }
      for (it in 1:35) {
        s1 <- lp_cuts_given_beta(p, beta, sub); if (is.null(s1)) break
        alpha <- s1$alpha; if (s1$viol < v_sub) v_sub <- s1$viol
        s2 <- lp_cuts_given_alpha(p, alpha, sub); if (is.null(s2)) break
        beta <- s2$beta; if (s2$viol < v_sub) v_sub <- s2$viol
        if (v_sub <= 1e-8) break
      }
      if (v_sub <= 1e-8) break
    }
    if (v_sub <= 1e-6) n_drop_feas <- n_drop_feas + 1L
  }
  cat(sprintf("%-14s (%2d cuts): heavy min_viol = %.6f | leave-one-out feasible = %d / %d\n",
              label, length(cut_rows), best_v, n_drop_feas, length(cut_rows)))
}

p4050 <- c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
p_diag <- c(0.113468, 0.030549, 3e-06, 0, 6.3e-05, 6e-06, 0.221597, 0.634314); p_diag <- p_diag / sum(p_diag)
set.seed(42); for (k in 1:40) d40 <- { p <- rgamma(8, 0.12); p / sum(p) }
set.seed(42); for (k in 1:175) d175 <- { p <- rgamma(8, 0.12); p / sum(p) }

heavy_check_iis(p4050, c(203, 202, 127, 142, 176), "anti_40_50 IIS")
heavy_check_iis(p_diag, c(195, 1, 204, 152, 99), "p_diag IIS")
heavy_check_iis(d175, c(43, 23, 195, 202, 203, 95), "d175 IIS")
heavy_check_iis(d40, c(99, 195, 118, 192, 127, 22, 175, 1, 44, 194, 202, 203), "d40 IIS")
