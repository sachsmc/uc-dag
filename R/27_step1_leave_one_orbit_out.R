# Step 1c: Test leave-one-orbit-out (dropping ONLY orbit o from all 204 cuts)
# across anti_40_50, p_diag, d40, d175, and all 28 Dirichlet(0.12) gaps!
# Also test a smart adversarial perturbation: take p_bdry on the smooth boundary dM_UC
# (strictly inside Evans) where ONLY a few orbits are active, push slightly outside along normal,
# and test leave-one-orbit-out!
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
oid <- integer(nrow(canon_P))
for (k in 1:nrow(canon_P)) {
  if (oid[k] != 0L) next
  mems <- sort(unique(na.omit(sapply(sym_perms, function(g)
    match(paste(c(canon_P[k, ][order(g$pp)], canon_M[k, ][order(g$pm)]), collapse = ","), keys_canon)))))
  oid[mems] <- max(oid) + 1L
}

evans_margin <- function(p) {
  one_xi <- function(xi) {
    p00 <- p[idx_xyz(xi, 0L, 0L)]; p01 <- p[idx_xyz(xi, 0L, 1L)]
    p10 <- p[idx_xyz(xi, 1L, 0L)]; p11 <- p[idx_xyz(xi, 1L, 1L)]
    lo <- p00 + p01; hi <- 1 - p10 - p11; if (lo > hi) return(hi - lo)
    d1 <- (1 + p00 - p11)^2 - 4 * p00; if (d1 < 0) return(d1)
    lo <- max(lo, ((1 + p00 - p11) - sqrt(d1)) / 2); hi <- min(hi, ((1 + p00 - p11) + sqrt(d1)) / 2)
    d2 <- (1 + p01 - p10)^2 - 4 * p01; if (d2 < 0) return(d2)
    lo <- max(lo, ((1 + p01 - p10) - sqrt(d2)) / 2); hi <- min(hi, ((1 + p01 - p10) + sqrt(d2)) / 2)
    hi - lo
  }
  min(one_xi(0L), one_xi(1L))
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
is_still_infeasible <- function(p, cut_rows, thresh = 1e-5) {
  seeds <- list(c(1,0,0,0), c(0,1,0,0), c(0,0,1,0), c(0,0,0,1),
                c(0.5,0.5,0,0), c(0.5,0,0.5,0), c(0.5,0,0,0.5),
                c(0,0.5,0.5,0), c(0,0.5,0,0.5), c(0,0,0.5,0.5), c(0.25,0.25,0.25,0.25))
  best_v <- Inf
  for (r in 1:(length(seeds) + 25L)) {
    beta <- if (r <= length(seeds)) seeds[[r]] else { b <- rgamma(4, 0.25); b / sum(b) }
    prev <- Inf
    for (it in 1:35) {
      s1 <- lp_cuts_given_beta(p, beta, cut_rows); if (is.null(s1)) break
      alpha <- s1$alpha; if (s1$viol < best_v) best_v <- s1$viol
      s2 <- lp_cuts_given_alpha(p, alpha, cut_rows); if (is.null(s2)) break
      beta <- s2$beta; if (s2$viol < best_v) best_v <- s2$viol
      if (best_v <= thresh || abs(prev - s2$viol) <= 1e-12) break
      prev <- s2$viol
    }
    if (best_v <= thresh) return(FALSE)
  }
  TRUE
}

# Collect all 28 gaps + anti_40_50 + p_diag + d40 + d175
set.seed(999)
draws <- lapply(1:1000, function(k) { p <- rgamma(8, 0.12); p / sum(p) })
gaps <- list(
  anti_40_50 = c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0),
  p_diag = { q <- c(0.113468, 0.030549, 3e-06, 0, 6.3e-05, 6e-06, 0.221597, 0.634314); q / sum(q) }
)
for (k in seq_along(draws)) {
  p <- draws[[k]]
  if (evans_margin(p) > 0 && is_still_infeasible(p, 1:204, 1e-5)) gaps[[paste0("g", k)]] <- p
}
cat("=== Leave-one-orbit-out across", length(gaps), "confirmed gaps ===\n")
for (o in 1:24) {
  rows_minus <- which(oid != o)
  n_rel <- sum(!sapply(gaps, function(p) is_still_infeasible(p, rows_minus, 1e-5)))
  if (n_rel > 0) cat(sprintf("Dropping Orbit %2d (size %2d) relaxes %d / %d gaps!\n", o, sum(oid == o), n_rel, length(gaps)))
}

# Also test: Can a SMALL subset like {1, 7, 14, 15, 17, 21, 24} or {1, 2, 3, ...} reject ALL 30 gaps?
# Better: check if ANY single orbit is NEVER needed when we greedily drop orbits in reverse/random orders!
cur <- 1:24
for (o in 24:1) {
  cand <- setdiff(cur, o)
  rows_c <- which(oid %in% cand)
  if (all(sapply(gaps, function(p) is_still_infeasible(p, rows_c, 1e-5)))) {
    cur <- cand
  }
}
cat("\nReverse-greedy minimal orbit cover for all", length(gaps), "gaps:",
    paste(cur, collapse=","), "(", sum(oid %in% cur), "cuts)\n")
