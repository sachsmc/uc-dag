# Option A Step 12: High-precision UC oracle (with vertex/edge/face seeds + exact 2D check)
# and re-audit of Missed #1..#6 + the 67 caught gaps from R/13
suppressPackageStartupMessages({
  library(lpSolve)
})
source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/04_optionA_canonical_orbits_and_2D.R")

# Upgrade uc_altlp with deterministic vertex/edge/face seeds + 80 iters
uc_altlp_exact <- function(p, n_rand = 80L) {
  seeds <- list(
    c(1,0,0,0), c(0,1,0,0), c(0,0,1,0), c(0,0,0,1),
    c(0.5,0.5,0,0), c(0.5,0,0.5,0), c(0.5,0,0,0.5),
    c(0,0.5,0.5,0), c(0,0.5,0,0.5), c(0,0,0.5,0.5),
    c(1/3,1/3,1/3,0), c(1/3,1/3,0,1/3), c(1/3,0,1/3,1/3), c(0,1/3,1/3,1/3),
    c(0.25,0.25,0.25,0.25)
  )
  best <- list(min_l1 = Inf, alpha = NULL, beta = NULL)
  total <- length(seeds) + n_rand
  for (r in 1:total) {
    beta <- if (r <= length(seeds)) seeds[[r]] else { b <- rgamma(4, 0.25); b / sum(b) }
    prev <- Inf
    for (it in 1:60) {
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

# Re-check Missed #1..#6 from R/13 verbatim!
missed_pts <- list(
  m1 = c(0, 0, 0.7046, 0.001, 0.0023, 0.2896, 0.0012, 0.0012),
  m2 = c(1e-04, 0, 0, 0.0297, 0.0013, 4e-04, 0.9684, 1e-04),
  m3 = c(0.0068, 4e-04, 3e-04, 0, 0.0346, 0, 0, 0.9578),
  m4 = c(0.7046, 0, 0, 0.2888, 0.0017, 0.0048, 2e-04, 0),
  m5 = c(0, 0.0963, 0, 0, 0.9037, 0, 0, 0),
  m6 = c(0, 0.9841, 0.0156, 0, 1e-04, 0, 1e-04, 0)
)
cat("\n=== Exact check of Missed #1..#6 ===\n")
for (nm in names(missed_pts)) {
  p <- missed_pts[[nm]]; p <- p / sum(p)
  res <- uc_altlp_exact(p, n_rand = 100L)
  M_vec <- as.numeric(outer(res$alpha, res$beta))
  viols <- as.numeric(canon_M %*% M_vec) - as.numeric(canon_P %*% p)
  cat(sprintf("%s: L1 = %.8f | max_cut_viol = %.8f | alpha=(%s) | beta=(%s)\n",
              nm, res$min_l1, max(viols),
              paste(round(res$alpha, 4), collapse=","),
              paste(round(res$beta, 4), collapse=",")))
}
