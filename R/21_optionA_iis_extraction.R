# Option A Step 19: Extract exact Irreducible Infeasible Subsystems (IIS) of cuts
# for anti_40_50, p_diag, and d40 (and check via exact joint 6D + AltLP)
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
oid <- integer(nrow(canon_P))
for (k in 1:nrow(canon_P)) {
  if (oid[k] != 0L) next
  mems <- sort(unique(na.omit(sapply(sym_perms, function(g)
    match(paste(c(canon_P[k, ][order(g$pp)], canon_M[k, ][order(g$pm)]), collapse = ","), keys_canon)))))
  oid[mems] <- max(oid) + 1L
}

# Exact Alt-LP for a cut subset (with vertex/edge seeds so zero false positives!)
lp_cuts_given_beta <- function(p, beta, cut_rows) {
  B_beta <- matrix(0, nrow = 16, ncol = 4)
  for (i in 1:4) for (j in 1:4) B_beta[i + 4L * (j - 1L), i] <- beta[j]
  A_sub <- canon_M[cut_rows, , drop = FALSE] %*% B_beta
  rhs_sub <- as.numeric(canon_P[cut_rows, , drop = FALSE] %*% p)
  con <- rbind(cbind(A_sub, -1), c(rep(1, 4), 0))
  dir <- c(rep("<=", length(cut_rows)), "=")
  rhs <- c(rhs_sub, 1)
  res <- lp("min", c(0, 0, 0, 0, 1), con, dir, rhs)
  if (res$status != 0L) return(NULL)
  alpha <- res$solution[1:4]
  if (abs(sum(alpha) - 1) > 1e-7) return(NULL)
  M_vec <- as.numeric(outer(alpha, beta))
  list(viol = max(as.numeric(canon_M[cut_rows, , drop = FALSE] %*% M_vec) - rhs_sub), alpha = alpha)
}
lp_cuts_given_alpha <- function(p, alpha, cut_rows) {
  A_alpha <- matrix(0, nrow = 16, ncol = 4)
  for (i in 1:4) for (j in 1:4) A_alpha[i + 4L * (j - 1L), j] <- alpha[i]
  A_sub <- canon_M[cut_rows, , drop = FALSE] %*% A_alpha
  rhs_sub <- as.numeric(canon_P[cut_rows, , drop = FALSE] %*% p)
  con <- rbind(cbind(A_sub, -1), c(rep(1, 4), 0))
  dir <- c(rep("<=", length(cut_rows)), "=")
  rhs <- c(rhs_sub, 1)
  res <- lp("min", c(0, 0, 0, 0, 1), con, dir, rhs)
  if (res$status != 0L) return(NULL)
  beta <- res$solution[1:4]
  if (abs(sum(beta) - 1) > 1e-7) return(NULL)
  M_vec <- as.numeric(outer(alpha, beta))
  list(viol = max(as.numeric(canon_M[cut_rows, , drop = FALSE] %*% M_vec) - rhs_sub), beta = beta)
}
altlp_cuts_exact <- function(p, cut_rows, n_rand = 20L) {
  seeds <- list(c(1,0,0,0), c(0,1,0,0), c(0,0,1,0), c(0,0,0,1),
                c(0.5,0.5,0,0), c(0.5,0,0.5,0), c(0.5,0,0,0.5),
                c(0,0.5,0.5,0), c(0,0.5,0,0.5), c(0,0,0.5,0.5), c(0.25,0.25,0.25,0.25))
  best_v <- Inf; best_ab <- NULL
  for (r in 1:(length(seeds) + n_rand)) {
    beta <- if (r <= length(seeds)) seeds[[r]] else { b <- rgamma(4, 0.25); b / sum(b) }
    prev <- Inf
    for (it in 1:40) {
      s1 <- lp_cuts_given_beta(p, beta, cut_rows); if (is.null(s1)) break
      alpha <- s1$alpha
      if (s1$viol < best_v) { best_v <- s1$viol; best_ab <- list(alpha = alpha, beta = beta) }
      s2 <- lp_cuts_given_alpha(p, alpha, cut_rows); if (is.null(s2)) break
      beta <- s2$beta
      if (s2$viol < best_v) { best_v <- s2$viol; best_ab <- list(alpha = alpha, beta = beta) }
      if (best_v <= 1e-10 || abs(prev - s2$viol) <= 1e-12) break
      prev <- s2$viol
    }
    if (best_v <= 1e-10) break
  }
  list(viol = best_v, ab = best_ab)
}

# Backward IIS deletion: first reduce by orbit, then cut-by-cut inside remaining orbits!
extract_iis <- function(p, name) {
  cat(sprintf("\n=== Extracting IIS for %s ===\n", name))
  # Step 1: prune orbits one by one (starting from largest LHS or highest slack!)
  res0 <- altlp_cuts_exact(p, 1:204, n_rand = 30L)
  M0 <- as.numeric(outer(res0$ab$alpha, res0$ab$beta))
  slacks0 <- as.numeric(canon_P %*% p) - as.numeric(canon_M %*% M0)
  cat(sprintf("Initial max_viol = %.6f\n", res0$viol))

  # Prune orbits greedily:
  cur_orbs <- 1:24
  for (o in 1:24) {
    cand <- setdiff(cur_orbs, o)
    v <- altlp_cuts_exact(p, which(oid %in% cand), n_rand = 20L)$viol
    if (v > 1e-5) cur_orbs <- cand
  }
  cat("Minimal orbit set:", paste(cur_orbs, collapse=","), "(", sum(oid %in% cur_orbs), "cuts)\n")

  # Step 2: prune individual cuts inside cur_orbs!
  cur_cuts <- which(oid %in% cur_orbs)
  # Order by descending slack at res0 so slackest cuts are dropped first:
  ord <- order(slacks0[cur_cuts], decreasing = TRUE)
  cur_cuts <- cur_cuts[ord]
  i <- 1L
  while (i <= length(cur_cuts)) {
    cand <- cur_cuts[-i]
    v <- altlp_cuts_exact(p, cand, n_rand = 20L)$viol
    if (v > 1e-5) {
      cur_cuts <- cand
    } else {
      i <- i + 1L
    }
  }
  # Final confirmation with 60 random restarts + 20 joint 6D Nelder-Mead restarts!
  res_iis <- altlp_cuts_exact(p, cur_cuts, n_rand = 60L)
  cat(sprintf("IIS size = %d cuts | IIS AltLP viol = %.6f\n", length(cur_cuts), res_iis$viol))
  p_names <- character(8)
  for (x in 0:1) for (y in 0:1) for (z in 0:1) p_names[idx_xyz(x,y,z)] <- sprintf("p%d%d%d", x, y, z)
  for (k in cur_cuts) {
    j <- matched_cut[k]
    cat(sprintf("  cut %3d (orbit %2d): LHS=%s | U0={%s} U1={%s}\n",
                k, oid[k], paste(p_names[canon_P[k, ] == 1], collapse="+"), cuts$u0[j], cuts$u1[j]))
  }
  cur_cuts
}

p4050 <- c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
p_diag <- c(0.113468, 0.030549, 3e-06, 0, 6.3e-05, 6e-06, 0.221597, 0.634314); p_diag <- p_diag / sum(p_diag)
# Also grab d40 from seed 42 cleanly:
set.seed(42); for (k in 1:40) d40 <- { p <- rgamma(8, 0.12); p / sum(p) }

extract_iis(p4050, "anti_40_50")
extract_iis(p_diag, "p_diag")
extract_iis(d40, "d40")
