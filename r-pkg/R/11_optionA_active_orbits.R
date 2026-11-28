# Option A Step 9: Find WHICH orbits (out of 1..24) reject k=445, k=307, k=194, k=213
# and find a minimal generating subset of orbits across all 11 gaps!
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

altlp_cuts <- function(p, cut_rows, n_restarts = 40L) {
  best_v <- Inf
  best_ab <- NULL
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

# Reconstruct gaps cleanly without mixing RNG with uc_altlp restarts
set.seed(2026)
p_pool <- lapply(1:500, function(k) { p <- rgamma(8, 0.15); p / sum(p) })
gaps <- list()
for (k in seq_along(p_pool)) {
  p <- p_pool[[k]]
  if (!evans_both(p)$ok) next
  v_all <- uc_altlp(p, n_restarts = 30L)$min_l1
  if (v_all > 1e-6) {
    v_all2 <- uc_altlp(p, n_restarts = 80L)$min_l1
    if (v_all2 > 1e-6) gaps[[as.character(k)]] <- p
  }
}
cat("\n=== Gaps found in clean pool:", length(gaps), "===\n")
# Pick up to 5 largest gaps that pass {1, 10, 6, 24}
rows_sub <- which(oid %in% c(1, 10, 6, 24))
for (nm in names(gaps)) {
  p <- gaps[[nm]]
  res_sub <- altlp_cuts(p, rows_sub, n_restarts = 40L)
  if (res_sub$viol <= 1e-6) {
    cat(sprintf("\n=== Gap k=%s passes {1,10,6,24}: p = (%s) ===\n", nm, paste(round(p, 4), collapse=", ")))
    M_vec <- as.numeric(outer(res_sub$ab$alpha, res_sub$ab$beta))
    viols <- as.numeric(canon_M %*% M_vec) - as.numeric(canon_P %*% p)
    orb_max <- tapply(viols, oid, max)
    cat("Orbits violated at {1,10,6,24}-solution:", paste(names(orb_max)[orb_max > 1e-5], collapse=", "), "\n")
    essential <- integer(0)
    for (o in 1:24) {
      v_minus <- altlp_cuts(p, which(oid != o), n_restarts = 25L)$viol
      if (v_minus <= 1e-6) essential <- c(essential, o)
    }
    cat("Essential single orbits (dropping drops rejection):",
        if (length(essential) == 0) "none" else paste(essential, collapse=", "), "\n")
  }
}
