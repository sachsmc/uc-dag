# Option A Step 6: Exact elimination of t (given a0, a1, b0, b1, s) across all 204 cuts,
# plus exact LP/bilinear analysis of the (a0, a1, b0, b1) reduced system!
source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/04_optionA_canonical_orbits_and_2D.R")

# Parameterize:
# alpha(a0, a1, s) = (s, a1 - s, a0 - s, 1 - a0 - a1 + s) = alpha0(a0, a1) + s * v_st
# beta(b0, b1, t)  = (t, b1 - t, b0 - t, 1 - b0 - b1 + t) = beta0(b0, b1)  + t * v_st
v_st <- c(1, -1, -1, 1)

# For fixed (p, a0, a1, b0, b1) and fixed s in [max(0, a0+a1-1), min(a0, a1)]:
# Every one of the 204 cuts has the form:
#   c0(s) + c1(s) * t <= p_lhs
# i.e. c1(s) * t <= p_lhs - c0(s), which gives an exact interval [t_lo(s), t_hi(s)]!
# Check that eliminating t leaves a 1D interval intersection in s, whose endpoints are
# rational linear functions of s!
t_interval_given_s <- function(p, a0, a1, b0, b1, s) {
  alpha <- c(s, a1 - s, a0 - s, 1 - a0 - a1 + s)
  beta0 <- c(0, b1, b0, 1 - b0 - b1)
  # M_cut * (alpha x (beta0 + t * v_st)) <= P_cut * p
  # = (M_cut * (alpha x beta0)) + t * (M_cut * (alpha x v_st)) <= P_cut * p
  M0 <- as.numeric(outer(alpha, beta0))
  M1 <- as.numeric(outer(alpha, v_st))
  rhs0 <- as.numeric(canon_M %*% M0)
  slope_t <- as.numeric(canon_M %*% M1)
  lhs_p <- as.numeric(canon_P %*% p)
  slack0 <- lhs_p - rhs0 # need slope_t * t <= slack0

  t_lo <- max(0, b0 + b1 - 1)
  t_hi <- min(b0, b1)
  for (k in seq_along(slope_t)) {
    sl <- slope_t[k]
    if (abs(sl) < 1e-14) {
      if (slack0[k] < -1e-12) return(c(1, -1)) # infeasible
    } else if (sl > 0) {
      t_hi <- min(t_hi, slack0[k] / sl)
    } else {
      t_lo <- max(t_lo, slack0[k] / sl)
    }
  }
  c(t_lo, t_hi)
}

# Cross-check: Does max_s (t_hi(s) - t_lo(s)) >= 0 over s in [s_lo, s_hi] match Alt-LP?
# Check on anti_40_50 vs anti_45_45 and p_diag!
check_st_for_marginals <- function(p, a0, a1, b0, b1) {
  s_lo <- max(0, a0 + a1 - 1); s_hi <- min(a0, a1)
  ss <- seq(s_lo, s_hi, length.out = 201)
  gaps <- sapply(ss, function(s) { iv <- t_interval_given_s(p, a0, a1, b0, b1, s); iv[2] - iv[1] })
  max(gaps)
}

cat("\n=== Exact (s, t) check at optimal marginals for anti_45_45 vs anti_40_50 ===\n")
p4545 <- c(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
p4050 <- c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
# For anti_45_45: alpha=(0, 0.1, 0.9, 0) -> a0=0.9, a1=0.1, s=0; beta=(0.5, 0, 0, 0.5) -> b0=0.5, b1=0.5, t=0.5
cat("anti_45_45 at (a0=0.9, a1=0.1, b0=0.5, b1=0.5): max(t_hi - t_lo) =",
    check_st_for_marginals(p4545, 0.9, 0.1, 0.5, 0.5), "\n")
# For anti_40_50: at (a0=0.9, a1=0.1, b0=5/9, b1=5/9):
cat("anti_40_50 at (a0=0.9, a1=0.1, b0=5/9, b1=5/9): max(t_hi - t_lo) =",
    check_st_for_marginals(p4050, 0.9, 0.1, 5/9, 5/9), "\n")

# Now check: How many of the 204 cuts are EVEN NEEDED when M = alpha x beta?
#Wait: check the 16 purely-marginal cuts (Orbits 1 + 10) ALONE on our 7 sparse Dirichlet gaps!
# Recall Orbit 1 = Evans single-cell bounds (8 eqs), Orbit 10 = cross-X rectangular cuts (8 eqs)!
# Let's test if ANY of the 7 sparse Dirichlet gaps from Phase 1 are ALREADY ruled out by Orbit 1 + Orbit 10
# (i.e., by (a0, a1, b0, b1) alone BEFORE (s, t)!)!
source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/01_phase1_exploration.R")
orb_1_10_idx <- which(oid %in% c(1, 10))
cat("\nNumber of (s, t)-independent cuts (Orbits 1 & 10):", length(orb_1_10_idx), "\n")

# Check whether (a0, a1, b0, b1) exists for Orbits 1 & 10 on anti_40_50 and p_diag:
check_orbit_1_10 <- function(p) {
  best <- Inf
  for (r in 1:40) {
    par0 <- if (r == 1) rep(0, 4) else rnorm(4, 0, 1.5)
    f <- function(par) {
      ab <- 1 / (1 + exp(-par))
      a0 <- ab[1]; a1 <- ab[2]; b0 <- ab[3]; b1 <- ab[4]
      alpha <- c(0, a1, a0, 1 - a0 - a1)
      beta <- c(0, b1, b0, 1 - b0 - b1)
      # Note: Orbits 1 & 10 are independent of s, t, so any s,t (even 0) gives the exact value!
      M_vec <- as.numeric(outer(alpha, beta))
      max(as.numeric(canon_M[orb_1_10_idx, ] %*% M_vec) - as.numeric(canon_P[orb_1_10_idx, ] %*% p))
    }
    fit <- optim(par0, f, method = "Nelder-Mead", control = list(maxit = 400))
    if (fit$value < best) best <- fit$value
    if (best <= 1e-10) break
  }
  best
}
cat("Orbits 1+10 min violation on anti_40_50:", check_orbit_1_10(p4050), "\n")
p_diag <- c(0.113468, 0.030549, 3e-06, 0, 6.3e-05, 6e-06, 0.221597, 0.634314)
p_diag <- p_diag / sum(p_diag)
cat("Orbits 1+10 min violation on p_diag    :", check_orbit_1_10(p_diag), "\n")
