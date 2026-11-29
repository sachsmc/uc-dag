# Option A Step 14:
# 1) Exact boundary characterization on the 4-cell support faces (e.g. anti-diagonal {010, 001, 110, 101})
# 2) Leave-one-orbit-out & active-orbit profile on m1..m4 and boundary points of (Evans \ UC)
suppressPackageStartupMessages({
  library(lpSolve)
})
source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/04_optionA_canonical_orbits_and_2D.R")

uc_altlp_exact <- function(p, n_rand = 50L) {
  seeds <- list(
    c(1,0,0,0), c(0,1,0,0), c(0,0,1,0), c(0,0,0,1),
    c(0.5,0.5,0,0), c(0.5,0,0.5,0), c(0.5,0,0,0.5),
    c(0,0.5,0.5,0), c(0,0.5,0,0.5), c(0,0,0.5,0.5),
    c(0.25,0.25,0.25,0.25)
  )
  best <- list(min_l1 = Inf, alpha = NULL, beta = NULL)
  for (r in 1:(length(seeds) + n_rand)) {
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

# PART 1: Probe the 4-cell anti-diagonal face:
# a = p(0,1,0), b = p(0,0,1), c = p(1,1,0), d = p(1,0,1), others = 0
# Notice: on this face, Evans holds near the center! Let's check for general (b, c)
# WHICH values of `a` (with d = 1 - b - c - a) are UC-feasible!
cat("\n=== PART 1: 4-cell anti-diagonal face (a=p010, b=p001, c=p110, d=p101) ===\n")
test_slices <- list(c(0.05, 0.05), c(0.05, 0.10), c(0.02, 0.08), c(0.10, 0.20), c(0.15, 0.15))
for (bc in test_slices) {
  b <- bc[1]; c_val <- bc[2]; rem <- 1 - b - c_val
  as_grid <- seq(0.05, rem - 0.05, by = 0.025)
  feas_a <- numeric(0); ev_a <- numeric(0)
  for (a in as_grid) {
    d <- rem - a
    p <- c(0, 0, a, c_val, b, d, 0, 0)
    if (evans_both(p)$ok) ev_a <- c(ev_a, a)
    if (uc_altlp_exact(p, n_rand = 40L)$min_l1 <= 1e-8) feas_a <- c(feas_a, a)
  }
  # Also optimize a directly to find exact feasible interval or point!
  cat(sprintf("b=%.2f, c=%.2f (a+d=%.2f): Evans a in [%.3f, %.3f] | UC grid hits: %s\n",
              b, c_val, rem,
              if (length(ev_a)) min(ev_a) else NA, if (length(ev_a)) max(ev_a) else NA,
              if (length(feas_a)) paste(round(feas_a, 3), collapse=",") else "NONE (narrow/codim-1!)"))
  # Fine sweep around rem/2 and around b*d = a*c or (a+b)=(c+d) etc.
  fine_a <- seq(0.001, rem - 0.001, length.out = 200)
  vals <- sapply(fine_a, function(a) uc_altlp_exact(c(0, 0, a, c_val, b, rem - a, 0, 0), n_rand = 25L)$min_l1)
  i_min <- which.min(vals)
  cat(sprintf("   min L1 = %.8f at a = %.5f, d = %.5f (a*d=%.5f, b*c=%.5f, a+c=%.4f, b+d=%.4f, a+b=%.4f, c+d=%.4f)\n",
              vals[i_min], fine_a[i_min], rem - fine_a[i_min],
              fine_a[i_min]*(rem - fine_a[i_min]), b*c_val,
              fine_a[i_min]+c_val, b+(rem-fine_a[i_min]),
              fine_a[i_min]+b, c_val+(rem-fine_a[i_min])))
  # Print any points with vals < 0.002
  near_zero <- fine_a[vals < 0.002]
  if (length(near_zero) > 0) {
    cat(sprintf("   UC_L1 < 0.002 for a in [%.4f, %.4f]\n", min(near_zero), max(near_zero)))
  }
}

# PART 2: Inspect active orbits & zero coordinates at optimal (alpha, beta) on m1..m4 and anti_40_50
cat("\n=== PART 2: Active orbits at boundary / gap points ===\n")
#Wait: for a gap point p, project to the boundary p_bdry along segment to uniform (1/8,...,1/8)!
p_unif <- rep(1/8, 8)
gap_list <- list(
  anti_40_50 = c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0),
  m1 = c(0, 0, 0.7046, 0.001, 0.0023, 0.2896, 0.0012, 0.0012),
  m2 = c(1e-04, 0, 0, 0.0297, 0.0013, 4e-04, 0.9684, 1e-04),
  m3 = c(0.0068, 4e-04, 3e-04, 0, 0.0346, 0, 0, 0.9578)
)
for (nm in names(gap_list)) {
  p <- gap_list[[nm]]; p <- p / sum(p)
  # Binary search t in [0, 1] for (1-t)*p_unif + t*p in UC:
  lo <- 0; hi <- 1
  for (it in 1:18) {
    mid <- 0.5 * (lo + hi)
    pm <- (1 - mid) * p_unif + mid * p
    if (uc_altlp_exact(pm, n_rand = 30L)$min_l1 <= 1e-8) lo <- mid else hi <- mid
  }
  p_bdry <- (1 - lo) * p_unif + lo * p
  res <- uc_altlp_exact(p_bdry, n_rand = 60L)
  M_vec <- as.numeric(outer(res$alpha, res$beta))
  slacks <- as.numeric(canon_P %*% p_bdry) - as.numeric(canon_M %*% M_vec)
  active_orbs <- sort(unique(oid[abs(slacks) < 1e-5]))
  cat(sprintf("%-10s -> boundary t*=%.5f | alpha=(%s) | beta=(%s) | active orbits: %s\n",
              nm, lo,
              paste(round(res$alpha, 4), collapse=","),
              paste(round(res$beta, 4), collapse=","),
              paste(active_orbs, collapse=",")))
}
