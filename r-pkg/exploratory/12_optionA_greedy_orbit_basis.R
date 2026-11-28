# Option A Step 10: Check minimal sufficient orbit subset across 1000 Dirichlet(0.15) samples + known gaps
source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/04_optionA_canonical_orbits_and_2D.R")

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

altlp_cuts <- function(p, cut_rows, n_restarts = 30L) {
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

set.seed(2026)
p_pool <- lapply(1:500, function(k) { p <- rgamma(8, 0.15); p / sum(p) })
gaps <- list(anti_40_50 = c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0))
for (k in seq_along(p_pool)) {
  p <- p_pool[[k]]
  if (!evans_both(p)$ok) next
  if (uc_altlp(p, n_restarts = 30L)$min_l1 > 1e-6) {
    if (uc_altlp(p, n_restarts = 80L)$min_l1 > 1e-6) gaps[[paste0("k", k)]] <- p
  }
}
cat("\n=== Testing candidate orbit subsets on", length(gaps), "confirmed gaps ===\n")

# Test greedy addition starting from {1}
selected <- c(1L)
for (step in 1:10) {
  rows_sel <- which(oid %in% selected)
  missed <- names(gaps)[sapply(gaps, function(p) altlp_cuts(p, rows_sel, 35L) <= 1e-6)]
  cat(sprintf("Orbits {%s} (%3d cuts): missed %d / %d\n",
              paste(selected, collapse=","), length(rows_sel), length(missed), length(gaps)))
  if (length(missed) == 0L) break
  # Score remaining orbits by how many missed gaps they reject when added to selected
  rem <- setdiff(1:24, selected)
  scores <- sapply(rem, function(o) {
    rows_try <- which(oid %in% c(selected, o))
    sum(sapply(missed, function(nm) altlp_cuts(gaps[[nm]], rows_try, 25L) > 1e-6))
  })
  best_o <- rem[which.max(scores)]
  cat("  -> Adding orbit", best_o, "(catches", max(scores), "of", length(missed), "missed)\n")
  selected <- c(selected, best_o)
}
