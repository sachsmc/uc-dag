# Verified Phase 1 exploration for binary UC model
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

idx_xyz <- function(x, y, z) 1L + x + 2L * y + 4L * z
rf_pairs <- expand.grid(b0 = 0:1, b1 = 0:1) # 1:(0,0), 2:(1,0), 3:(0,1), 4:(1,1)

build_uc_matrices <- function() {
  T_mat <- matrix(0, nrow = 8, ncol = 32)
  S_mat <- matrix(0, nrow = 16, ncol = 32)
  col_idx <- 0L
  for (x in 0:1) {
    for (j in 1:4) {
      y_val <- if (x == 0L) rf_pairs$b0[j] else rf_pairs$b1[j]
      for (i in 1:4) {
        z_val <- if (x == 0L) rf_pairs$b0[i] else rf_pairs$b1[i]
        col_idx <- col_idx + 1L
        T_mat[idx_xyz(x, y_val, z_val), col_idx] <- 1
        S_mat[i + 4L * (j - 1L), col_idx] <- 1
      }
    }
  }
  list(T = T_mat, S = S_mat)
}
mats <- build_uc_matrices()

# Cuts for cross-checking
yz_pairs <- expand.grid(y = 0:1, z = 0:1)
subsets_4 <- as.matrix(expand.grid(c(0,1), c(0,1), c(0,1), c(0,1)))
build_cuts <- function() {
  P_cut <- matrix(0, 256, 8)
  M_cut <- matrix(0, 256, 16)
  k <- 0L
  for (a in 1:16) {
    u0 <- subsets_4[a, ]
    for (b in 1:16) {
      u1 <- subsets_4[b, ]
      k <- k + 1L
      for (yz in 1:4) {
        if (u0[yz] == 1) P_cut[k, idx_xyz(0L, yz_pairs$y[yz], yz_pairs$z[yz])] <- 1
        if (u1[yz] == 1) P_cut[k, idx_xyz(1L, yz_pairs$y[yz], yz_pairs$z[yz])] <- 1
      }
      for (i in 1:4) {
        z0 <- rf_pairs$b0[i]; z1 <- rf_pairs$b1[i]
        for (j in 1:4) {
          y0 <- rf_pairs$b0[j]; y1 <- rf_pairs$b1[j]
          if (u0[1L + y0 + 2L * z0] == 1 && u1[1L + y1 + 2L * z1] == 1) {
            M_cut[k, i + 4L * (j - 1L)] <- 1
          }
        }
      }
    }
  }
  list(P = P_cut, M = M_cut)
}
cuts <- build_cuts()

max_cut_violation <- function(p, alpha, beta) {
  M_vec <- as.numeric(outer(alpha, beta))
  max(as.numeric(cuts$M %*% M_vec) - as.numeric(cuts$P %*% p))
}

# Verified LP steps (must check status == 0 and exact primal feasibility)
lp_given_beta <- function(p, beta) {
  B_beta <- matrix(0, nrow = 16, ncol = 4)
  for (i in 1:4) for (j in 1:4) B_beta[i + 4L * (j - 1L), i] <- beta[j]
  obj <- c(rep(0, 36), rep(1, 16))
  row1 <- cbind(mats$T, matrix(0, 8, 4), -diag(8), diag(8))
  row2 <- cbind(mats$S, -B_beta, matrix(0, 16, 16))
  row3 <- matrix(c(rep(0, 32), rep(1, 4), rep(0, 16)), nrow = 1)
  con <- rbind(row1, row2, row3)
  rhs <- c(p, rep(0, 16), 1)
  res <- lp("min", obj, con, rep("=", 25), rhs)
  if (res$status != 0L) return(NULL)
  r <- res$solution[1:32]
  alpha <- res$solution[33:36]
  if (abs(sum(alpha) - 1) > 1e-7 || any(alpha < -1e-9) || any(r < -1e-9)) return(NULL)
  alpha <- pmax(alpha, 0); alpha <- alpha / sum(alpha)
  M_vec <- as.numeric(outer(alpha, beta))
  if (max(abs(mats$S %*% r - M_vec)) > 1e-6) return(NULL)
  l1 <- sum(abs(mats$T %*% r - p))
  list(l1 = l1, alpha = alpha, r = r)
}

lp_given_alpha <- function(p, alpha) {
  A_alpha <- matrix(0, nrow = 16, ncol = 4)
  for (i in 1:4) for (j in 1:4) A_alpha[i + 4L * (j - 1L), j] <- alpha[i]
  obj <- c(rep(0, 36), rep(1, 16))
  row1 <- cbind(mats$T, matrix(0, 8, 4), -diag(8), diag(8))
  row2 <- cbind(mats$S, -A_alpha, matrix(0, 16, 16))
  row3 <- matrix(c(rep(0, 32), rep(1, 4), rep(0, 16)), nrow = 1)
  con <- rbind(row1, row2, row3)
  rhs <- c(p, rep(0, 16), 1)
  res <- lp("min", obj, con, rep("=", 25), rhs)
  if (res$status != 0L) return(NULL)
  r <- res$solution[1:32]
  beta <- res$solution[33:36]
  if (abs(sum(beta) - 1) > 1e-7 || any(beta < -1e-9) || any(r < -1e-9)) return(NULL)
  beta <- pmax(beta, 0); beta <- beta / sum(beta)
  M_vec <- as.numeric(outer(alpha, beta))
  if (max(abs(mats$S %*% r - M_vec)) > 1e-6) return(NULL)
  l1 <- sum(abs(mats$T %*% r - p))
  list(l1 = l1, beta = beta, r = r)
}

uc_altlp <- function(p, n_restarts = 30L, max_iter = 25L) {
  best_l1 <- Inf
  best_ab <- NULL
  init_betas <- list(
    c(0.25, 0.25, 0.25, 0.25),
    c(0.5, 0, 0, 0.5), c(0, 0.5, 0.5, 0),
    c(0.5, 0.5, 0, 0), c(0, 0, 0.5, 0.5),
    c(0.5, 0, 0.5, 0), c(0, 0.5, 0, 0.5)
  )
  for (r in 1:n_restarts) {
    beta <- if (r <= length(init_betas)) {
      init_betas[[r]]
    } else if (r <= length(init_betas) + 10L) {
      b <- rgamma(4, 0.2); b / sum(b)
    } else {
      b <- rgamma(4, 1); b / sum(b)
    }
    prev_l1 <- Inf
    for (it in 1:max_iter) {
      step1 <- lp_given_beta(p, beta)
      if (is.null(step1)) break
      alpha <- step1$alpha
      if (step1$l1 < best_l1) {
        best_l1 <- step1$l1
        best_ab <- list(alpha = alpha, beta = beta)
      }
      step2 <- lp_given_alpha(p, alpha)
      if (is.null(step2)) break
      beta <- step2$beta
      if (step2$l1 < best_l1) {
        best_l1 <- step2$l1
        best_ab <- list(alpha = alpha, beta = beta)
      }
      if (best_l1 <= 1e-11 || abs(prev_l1 - step2$l1) <= 1e-12) break
      prev_l1 <- step2$l1
    }
    if (best_l1 <= 1e-11) break
  }
  list(min_l1 = best_l1, alpha = best_ab$alpha, beta = best_ab$beta)
}

# Exact Evans check
evans_single_xi <- function(p, xi) {
  p00 <- p[idx_xyz(xi, 0L, 0L)]
  p01 <- p[idx_xyz(xi, 0L, 1L)]
  p10 <- p[idx_xyz(xi, 1L, 0L)]
  p11 <- p[idx_xyz(xi, 1L, 1L)]
  if (p00 == 0 && p01 == 0 && p10 + p11 <= 1 + 1e-12) return(list(ok = TRUE, margin = 1 - p10 - p11))
  if (p10 == 0 && p11 == 0 && p00 + p01 <= 1 + 1e-12) return(list(ok = TRUE, margin = 1 - p00 - p01))
  f_b <- function(b) max(p00 / b, p10 / (1 - b)) + max(p01 / b, p11 / (1 - b))
  cands <- c(
    p00 + p01, 1 - p10 - p11,
    if (p00 + p10 > 0) p00 / (p00 + p10) else 0.5,
    if (p01 + p11 > 0) p01 / (p01 + p11) else 0.5,
    if (p00 + p11 > 0) sqrt(p00) / (sqrt(p00) + sqrt(p11)) else 0.5,
    if (p01 + p10 > 0) sqrt(p01) / (sqrt(p01) + sqrt(p10)) else 0.5
  )
  cands <- cands[cands > 1e-12 & cands < 1 - 1e-12]
  opt <- optimize(f_b, interval = c(1e-12, 1 - 1e-12))
  min_val <- min(c(opt$objective, sapply(cands, f_b)))
  list(ok = (min_val <= 1 + 1e-11), margin = 1 - min_val)
}
evans_both <- function(p) {
  e0 <- evans_single_xi(p, 0L)
  e1 <- evans_single_xi(p, 1L)
  list(ok = e0$ok && e1$ok, margin = min(e0$margin, e1$margin))
}

cat("=== Verified 1D slice: p(0,1,0)=a, p(0,0,1)=0.05, p(1,1,0)=0.05, p(1,0,1)=0.90-a ===\n")
for (a in seq(0.05, 0.50, by = 0.025)) {
  d <- 0.90 - a
  pt <- c(0, 0, a, 0.05, 0.05, d, 0, 0)
  ev <- evans_both(pt)
  uc <- uc_altlp(pt, n_restarts = 40L)
  cutv <- max_cut_violation(pt, uc$alpha, uc$beta)
  cat(sprintf("a=%.3f d=%.3f | Evans=%5s (margin=% .4f) | UC_L1=%.6f | cut_viol=%.6f\n",
              a, d, ev$ok, ev$margin, uc$min_l1, cutv))
}

cat("\n=== Verified non-convexity check ===\n")
# Explicit test: take two sparse UC distributions and their 50/50 midpoint
set.seed(99)
nc_sparse <- 0L
max_nc <- 0
best_pair <- NULL
for (k in 1:100) {
  a1 <- rgamma(4, 0.08); a1 <- a1/sum(a1); b1 <- rgamma(4, 0.08); b1 <- b1/sum(b1)
  q1 <- matrix(rbinom(16, 1, 0.5), 4, 4)
  M1 <- outer(a1, b1); p1 <- as.numeric(mats$T %*% c(as.numeric(M1*q1), as.numeric(M1*(1-q1))))
  a2 <- rgamma(4, 0.08); a2 <- a2/sum(a2); b2 <- rgamma(4, 0.08); b2 <- b2/sum(b2)
  q2 <- matrix(rbinom(16, 1, 0.5), 4, 4)
  M2 <- outer(a2, b2); p2 <- as.numeric(mats$T %*% c(as.numeric(M2*q2), as.numeric(M2*(1-q2))))
  pm <- 0.5 * p1 + 0.5 * p2
  res <- uc_altlp(pm, n_restarts = 25L)
  if (res$min_l1 > 1e-6) {
    nc_sparse <- nc_sparse + 1L
    if (res$min_l1 > max_nc) {
      max_nc <- res$min_l1
      best_pair <- list(p1 = p1, p2 = p2, pm = pm, res = res, ev = evans_both(pm))
    }
  }
}
cat("Verified non-convexity hits (100 sparse UC pairs):", nc_sparse, "max L1:", max_nc, "\n")
if (!is.null(best_pair)) {
  cat("Worst midpoint Evans ok=", best_pair$ev$ok, "margin=", best_pair$ev$margin, "\n")
  cat("p1:", round(best_pair$p1, 4), "\n")
  cat("p2:", round(best_pair$p2, 4), "\n")
  cat("pm:", round(best_pair$pm, 4), "\n")
}

cat("\n=== Checking rcdd::scdd on the (p, M) polytope (32 vertices in R^24) ===\n")
# Each column j of rbind(mats$T, mats$S) is a vertex in R^24!
#Wait: check affine dimension and try scdd with a quick timing!
V_mat <- t(rbind(mats$T, mats$S)) # 32 x 24
cat("V_mat dim:", dim(V_mat), "rank:", qr(cbind(1, V_mat))$rank, "\n")
# Let's see how fast rcdd runs on V-rep (exact rational)
V_rep <- makeV(d2q(V_mat))
t0 <- proc.time()
H_rep <- tryCatch(scdd(V_rep), error = function(e) e)
t1 <- proc.time()
if (inherits(H_rep, "error")) {
  cat("scdd error:", H_rep$message, "\n")
} else {
  cat("scdd finished in", (t1 - t0)[3], "sec! H rows:", nrow(H_rep$output),
      "linearity rows:", length(H_rep$linearity), "\n")
}
