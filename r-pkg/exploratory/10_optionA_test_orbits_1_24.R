# Option A Step 8: Test whether Orbits {1, 24} (or small subsets) vs All 24 orbits differ!
source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/04_optionA_canonical_orbits_and_2D.R")

# Fix: check the 5 sparse Dirichlet(0.15) gap candidates with 200 restarts of Alt-LP
set.seed(123)
gaps <- list(c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0))
for (k in 1:300) {
  p <- rgamma(8, 0.15); p <- p / sum(p)
  if (evans_both(p)$ok) {
    res <- uc_altlp(p, n_restarts = 20L)
    if (res$min_l1 > 1e-6) {
      res200 <- uc_altlp(p, n_restarts = 120L)
      cat(sprintf("k=%3d: L1(20)=%.6f -> L1(120)=%.6f\n", k, res$min_l1, res200$min_l1))
      if (res200$min_l1 > 1e-5) gaps[[length(gaps) + 1L]] <- p
    }
  }
}
cat("True gaps (confirmed at 120 Alt-LP restarts):", length(gaps), "\n")

# Exact LP given beta for a SUBSET of cut rows!
# Wait: for fixed beta, checking whether alpha exists satisfying cut_rows ONLY is an LP in alpha (4 vars)!
# Let's write an Alt-LP / exact LP check for a cut subset (requires sum(alpha)=1, alpha>=0, M_cut %*% (alpha x beta) <= P_cut %*% p):
lp_cuts_given_beta <- function(p, beta, cut_rows) {
  # Vars: alpha (4), slack t (1) -> minimize t s.t. M_cut %*% (B_beta %*% alpha) - P_cut %*% p <= t
  B_beta <- matrix(0, nrow = 16, ncol = 4)
  for (i in 1:4) for (j in 1:4) B_beta[i + 4L * (j - 1L), i] <- beta[j]
  A_sub <- cuts$M[cut_rows, , drop = FALSE] %*% B_beta # m x 4
  rhs_sub <- as.numeric(cuts$P[cut_rows, , drop = FALSE] %*% p)
  # Wait: use canon_M / canon_P!
  A_sub <- canon_M[cut_rows, , drop = FALSE] %*% B_beta
  rhs_sub <- as.numeric(canon_P[cut_rows, , drop = FALSE] %*% p)
  con <- rbind(cbind(A_sub, -1), c(rep(1, 4), 0))
  dir <- c(rep("<=", length(cut_rows)), "=")
  rhs <- c(rhs_sub, 1)
  res <- lp("min", c(0, 0, 0, 0, 1), con, dir, rhs) # note t can be negative? lpSolve assumes vars >= 0!
  # Shift t = t_pos - t_neg or bound t >= 0 (we only care about positive violation t > 0!)
  if (res$status != 0L) return(NULL)
  alpha <- res$solution[1:4]
  if (abs(sum(alpha) - 1) > 1e-7) return(NULL)
  M_vec <- as.numeric(outer(alpha, beta))
  viol <- max(as.numeric(canon_M[cut_rows, , drop = FALSE] %*% M_vec) - rhs_sub)
  list(viol = viol, alpha = alpha)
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
  viol <- max(as.numeric(canon_M[cut_rows, , drop = FALSE] %*% M_vec) - rhs_sub)
  list(viol = viol, beta = beta)
}

altlp_cuts <- function(p, cut_rows, n_restarts = 40L) {
  best_v <- Inf
  init_betas <- list(
    c(0.25, 0.25, 0.25, 0.25),
    c(0.5, 0, 0, 0.5), c(0, 0.5, 0.5, 0),
    c(0.5, 0.5, 0, 0), c(0, 0, 0.5, 0.5),
    c(0.5, 0, 0.5, 0), c(0, 0.5, 0, 0.5)
  )
  for (r in 1:n_restarts) {
    beta <- if (r <= length(init_betas)) init_betas[[r]] else { b <- rgamma(4, 0.2); b / sum(b) }
    prev <- Inf
    for (it in 1:25) {
      s1 <- lp_cuts_given_beta(p, beta, cut_rows); if (is.null(s1)) break
      alpha <- s1$alpha; if (s1$viol < best_v) best_v <- s1$viol
      s2 <- lp_cuts_given_alpha(p, alpha, cut_rows); if (is.null(s2)) break
      beta <- s2$beta; if (s2$viol < best_v) best_v <- s2$viol
      if (best_v <= 1e-10 || abs(prev - s2$viol) <= 1e-12) break
      prev <- s2$viol
    }
    if (best_v <= 1e-10) break
  }
  best_v
}

cat("\n=== Exact Alt-LP comparison of Orbit subsets vs Full 204 cuts ===\n")
# Test on 1000 sparse Dirichlet(0.15) samples:
# How many pass Orbits {1}, {1,24}, {1,6,24}, {1,10,6,24}, vs All 24 orbits?
set.seed(2026)
rows_1 <- which(oid %in% c(1))
rows_1_24 <- which(oid %in% c(1, 24))
rows_1_6_24 <- which(oid %in% c(1, 6, 24))
rows_1_10_6_24 <- which(oid %in% c(1, 10, 6, 24))
rows_all <- seq_len(nrow(canon_P))

n_ev <- 0L; n_1_24 <- 0L; n_1_6_24 <- 0L; n_1_10_6_24 <- 0L; n_all <- 0L
diff_1_24_vs_all <- list()
for (k in 1:500) {
  p <- rgamma(8, 0.15); p <- p / sum(p)
  if (!evans_both(p)$ok) next
  n_ev <- n_ev + 1L
  v_all <- uc_altlp(p, n_restarts = 30L)$min_l1
  if (v_all <= 1e-6) {
    n_all <- n_all + 1L
    next
  }
  # Confirm v_all > 1e-5 with 80 restarts
  v_all2 <- uc_altlp(p, n_restarts = 80L)$min_l1
  if (v_all2 <= 1e-6) { n_all <- n_all + 1L; next }
  v124 <- altlp_cuts(p, rows_1_24, n_restarts = 40L)
  v1624 <- altlp_cuts(p, rows_1_6_24, n_restarts = 40L)
  v110624 <- altlp_cuts(p, rows_1_10_6_24, n_restarts = 40L)
  if (v124 <= 1e-6) n_1_24 <- n_1_24 + 1L
  if (v1624 <= 1e-6) n_1_6_24 <- n_1_6_24 + 1L
  if (v110624 <= 1e-6) n_1_10_6_24 <- n_1_10_6_24 + 1L
  if (v124 <= 1e-6) diff_1_24_vs_all[[length(diff_1_24_vs_all) + 1L]] <- list(p = p, v_all = v_all2)
  cat(sprintf("Gap #%d (k=%d): L1_all=%.5f | {1,24}=%.5f | {1,6,24}=%.5f | {1,10,6,24}=%.5f\n",
              length(diff_1_24_vs_all) + (v124 > 1e-6), k, v_all2, v124, v1624, v110624))
}
cat(sprintf("Summary (500 Dirichlet(0.15)): Evans ok=%d | UC ok=%d | Passed {1,24} but failed UC=%d | Passed {1,6,24} failed UC=%d | Passed {1,10,6,24} failed UC=%d\n",
            n_ev, n_all, n_1_24, n_1_6_24, n_1_10_6_24))
