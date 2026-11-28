# Option A Round 2:
# 1) Adversarial search for minimal sufficient orbit basis (among the 24 orbits)
# 2) Exact 2D (s, t) feasibility check via critical s-breakpoints (clearing linear denominators)
# 3) Inspect exact active cuts & algebraic equations on boundary/gap witnesses!
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/04_optionA_canonical_orbits_and_2D.R")

# Fast Alt-LP for any subset of canon_M / canon_P rows:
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

altlp_cuts <- function(p, cut_rows, n_restarts = 25L) {
  best_v <- Inf
  init_betas <- list(
    c(0.25, 0.25, 0.25, 0.25),
    c(0.5, 0, 0, 0.5), c(0, 0.5, 0.5, 0),
    c(0.5, 0.5, 0, 0), c(0, 0, 0.5, 0.5),
    c(0.5, 0, 0.5, 0), c(0, 0.5, 0, 0.5),
    c(1, 0, 0, 0), c(0, 1, 0, 0), c(0, 0, 1, 0), c(0, 0, 0, 1)
  )
  for (r in 1:n_restarts) {
    beta <- if (r <= length(init_betas)) init_betas[[r]] else { b <- rgamma(4, 0.2); b / sum(b) }
    prev <- Inf
    for (it in 1:25) {
      s1 <- lp_cuts_given_beta(p, beta, cut_rows); if (is.null(s1)) break
      alpha <- s1$alpha; if (s1$viol < best_v) best_v <- s1$viol
      s2 <- lp_cuts_given_alpha(p, alpha, cut_rows); if (is.null(s2)) break
      beta <- s2$beta; if (s2$viol < best_v) best_v <- s2$viol
      if (best_v <= 1e-9 || abs(prev - s2$viol) <= 1e-12) break
      prev <- s2$viol
    }
    if (best_v <= 1e-9) break
  }
  best_v
}

# Precompute 3000 sparse & structured test points passing Evans(0,1)
# Mix of: Dirichlet(0.15), Dirichlet(0.08), 4-cell sparse, 3-cell sparse, and convex combinations of non-adjacent extremes
set.seed(777)
cand_list <- list()
for (k in 1:2000) {
  a <- if (k <= 1200) 0.15 else if (k <= 1700) 0.08 else 0.35
  p <- rgamma(8, a); p <- p / sum(p)
  if (evans_both(p)$ok) cand_list[[length(cand_list) + 1L]] <- p
}
# Add 500 random 4-support sparse points (4 zeros, 4 Dirichlet(0.4))
for (k in 1:500) {
  p <- numeric(8)
  idx <- sample.int(8, 4)
  w <- rgamma(4, 0.4); p[idx] <- w / sum(w)
  if (evans_both(p)$ok) cand_list[[length(cand_list) + 1L]] <- p
}
cat("\n=== Pool passing Evans(0,1):", length(cand_list), "distributions ===\n")

# Filter to those that fail {1,7,3,6,8} vs fail full UC!
# First quickly check {1,7,3,6,8} (42 cuts - very fast!) vs full UC (204 cuts)
rows_base <- which(oid %in% c(1, 7, 3, 6, 8))
missed_by_base <- list()
caught_by_base <- 0L
for (idx in seq_along(cand_list)) {
  p <- cand_list[[idx]]
  v_sub <- altlp_cuts(p, rows_base, n_restarts = 20L)
  if (v_sub > 1e-5) {
    caught_by_base <- caught_by_base + 1L
  } else {
    # Check if full UC rejects it!
    v_full <- uc_altlp(p, n_restarts = 25L)$min_l1
    if (v_full > 1e-5) {
      # Confirm with 80 restarts on both!
      v_sub2 <- altlp_cuts(p, rows_base, n_restarts = 60L)
      v_full2 <- uc_altlp(p, n_restarts = 80L)$min_l1
      if (v_sub2 <= 1e-6 && v_full2 > 1e-5) {
        missed_by_base[[length(missed_by_base) + 1L]] <- list(p = p, l1 = v_full2)
      } else if (v_sub2 > 1e-5) {
        caught_by_base <- caught_by_base + 1L
      }
    }
  }
}
cat(sprintf("Caught by {1,7,3,6,8}: %d | Missed by {1,7,3,6,8} yet failed full UC: %d\n",
            caught_by_base, length(missed_by_base)))
if (length(missed_by_base) > 0) {
  for (i in seq_len(min(10, length(missed_by_base)))) {
    cat(sprintf("  Missed #%d: L1=%.6f | p=(%s)\n",
                i, missed_by_base[[i]]$l1, paste(round(missed_by_base[[i]]$p, 4), collapse=", ")))
  }
}

# Greedy completion from {1,7,3,6,8} if any missed!
selected <- c(1L, 7L, 3L, 6L, 8L)
if (length(missed_by_base) > 0) {
  rem_gaps <- lapply(missed_by_base, `[[`, "p")
  for (step in 1:15) {
    rows_sel <- which(oid %in% selected)
    still_missed <- which(sapply(rem_gaps, function(p) altlp_cuts(p, rows_sel, 35L) <= 1e-6))
    cat(sprintf("Orbits {%s} (%3d cuts): missed %d / %d\n",
                paste(selected, collapse=","), length(rows_sel), length(still_missed), length(rem_gaps)))
    if (length(still_missed) == 0L) break
    rem <- setdiff(1:24, selected)
    scores <- sapply(rem, function(o) {
      rows_try <- which(oid %in% c(selected, o))
      sum(sapply(still_missed, function(idx) altlp_cuts(rem_gaps[[idx]], rows_try, 25L) > 1e-6))
    })
    best_o <- rem[which.max(scores)]
    cat("  -> Adding orbit", best_o, "(catches", max(scores), "of", length(still_missed), "missed)\n")
    selected <- c(selected, best_o)
  }
}
