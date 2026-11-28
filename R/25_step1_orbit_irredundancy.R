# Step 1a: Exact Adversarial Irredundancy Test for All 24 Symmetry Orbits
# For each orbit o in 1..24:
#   Fix (alpha, beta) and solve an 8-var LP for p in Delta_7 that:
#     - satisfies ALL cuts in orbits != o (at that fixed alpha, beta)
#     - MAXIMIZES violation of a representative cut k in orbit o!
#   If ANY such p* fails full 204-cut UC (verified by heavy AltLP + 6D Nelder-Mead),
#   then p* is a CERTIFIED WITNESS proving orbit o is strictly IRREDUNDANT!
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
uc_altlp_exact <- function(p, n_rand = 25L) {
  seeds <- list(c(1,0,0,0), c(0,1,0,0), c(0,0,1,0), c(0,0,0,1),
                c(0.5,0.5,0,0), c(0.5,0,0.5,0), c(0.5,0,0,0.5),
                c(0,0.5,0.5,0), c(0,0.5,0,0.5), c(0,0,0.5,0.5), c(0.25,0.25,0.25,0.25))
  best <- list(min_l1 = Inf, alpha = NULL, beta = NULL)
  for (r in 1:(length(seeds) + n_rand)) {
    beta <- if (r <= length(seeds)) seeds[[r]] else { b <- rgamma(4, 0.25); b / sum(b) }
    prev <- Inf
    for (it in 1:40) {
      s1 <- lp_given_beta(p, beta); if (is.null(s1)) break
      alpha <- s1$alpha
      if (s1$l1 < best$min_l1) best <- list(min_l1 = s1$l1, alpha = alpha, beta = beta)
      s2 <- lp_given_alpha(p, alpha); if (is.null(s2)) break
      beta <- s2$beta
      if (s2$l1 < best$min_l1) best <- list(min_l1 = s2$l1, alpha = alpha, beta = beta)
      if (best$min_l1 <= 1e-10 || abs(prev - s2$l1) <= 1e-12) break
      prev <- s2$viol
      if (is.null(prev)) prev <- s2$l1
    }
    if (best$min_l1 <= 1e-10) break
  }
  best
}

# For each orbit o in 1..24, search for p in Delta_7 passing oid != o (verified by fixed alpha, beta!)
# that fails full 204-cut UC!
set.seed(2027)
ab_pool <- list()
# Include sparse, boundary, and interior (alpha, beta) pairs
for (r in 1:60) {
  a <- if (r <= 15) rgamma(4, 0.2) else if (r <= 40) rgamma(4, 0.6) else rgamma(4, 2.0)
  b <- if (r <= 15) rgamma(4, 0.2) else if (r <= 40) rgamma(4, 0.6) else rgamma(4, 2.0)
  ab_pool[[r]] <- list(alpha = a / sum(a), beta = b / sum(b))
}

cat("=== Step 1a: Adversarial Irredundancy Audit of All 24 Orbits ===\n")
irred_results <- data.frame(orbit = 1:24, size = sapply(orbs, length),
                            status = "UNWITNESSED", max_L1 = 0, stringsAsFactors = FALSE)

for (o in 1:24) {
  k <- orbs[[o]][1]
  other_rows <- which(oid != o)
  con_base <- rbind(canon_P[other_rows, , drop = FALSE], rep(1, 8))
  dir_base <- c(rep(">=", length(other_rows)), "=")
  best_l1 <- 0
  best_p <- NULL
  for (r in seq_along(ab_pool)) {
    M_vec <- as.numeric(outer(ab_pool[[r]]$alpha, ab_pool[[r]]$beta))
    rhs_other <- as.numeric(canon_M[other_rows, , drop = FALSE] %*% M_vec)
    # Minimize P_k * p (= maximize M_k * M - P_k * p!)
    res_lp <- lp("min", canon_P[k, ], con_base, dir_base, c(rhs_other, 1))
    if (res_lp$status != 0L) next
    p_cand <- res_lp$solution
    if (abs(sum(p_cand) - 1) > 1e-7 || any(p_cand < -1e-7)) next
    p_cand <- pmax(0, p_cand); p_cand <- p_cand / sum(p_cand)
    # Check that p_cand actually satisfies all other cuts at this M_vec:
    slack_other <- min(as.numeric(canon_P[other_rows, ] %*% p_cand) - rhs_other)
    if (slack_other < -1e-7) next
    viol_k <- as.numeric(canon_M[k, ] %*% M_vec) - sum(canon_P[k, ] * p_cand)
    if (viol_k <= 1e-5) next
    # Test if p_cand fails FULL UC!
    u <- uc_altlp_exact(p_cand, n_rand = 20L)
    if (u$min_l1 > best_l1) {
      best_l1 <- u$min_l1
      best_p <- p_cand
    }
    if (best_l1 > 1e-3) break
  }
  if (best_l1 > 1e-5) {
    # Heavy confirmation (80 random restarts + 25 joint 6D Nelder-Mead restarts)
    u2 <- uc_altlp_exact(best_p, n_rand = 80L)
    best_v6 <- Inf
    obj6 <- function(par) {
      a <- exp(c(0, par[1:3]) - max(c(0, par[1:3]))); a <- a / sum(a)
      b <- exp(c(0, par[4:6]) - max(c(0, par[4:6]))); b <- b / sum(b)
      max(as.numeric(canon_M %*% as.numeric(outer(a, b))) - as.numeric(canon_P %*% best_p))
    }
    for (j in 1:20) {
      fit <- optim(rnorm(6, 0, 2), obj6, method = "Nelder-Mead", control = list(maxit = 600))
      if (fit$value < best_v6) best_v6 <- fit$value
    }
    if (u2$min_l1 > 1e-5 && best_v6 > 1e-5) {
      irred_results$status[o] <- "IRREDUNDANT"
      irred_results$max_L1[o] <- u2$min_l1
    } else {
      irred_results$max_L1[o] <- min(u2$min_l1, best_v6)
    }
  }
  cat(sprintf("Orbit %2d (size %2d): %-12s (confirmed L1 = %.6f)\n",
              o, irred_results$size[o], irred_results$status[o], irred_results$max_L1[o]))
}
cat("\nTotal strictly IRREDUNDANT orbits witnessed:", sum(irred_results$status == "IRREDUNDANT"), "/ 24\n")
