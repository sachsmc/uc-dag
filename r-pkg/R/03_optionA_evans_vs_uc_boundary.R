# Option A Step 2:
# 1) Test McCormick / RLT linear relaxation of the 204 cut inequalities + M_ij = alpha_i * beta_j
# 2) Test 2D coupling rectangle (s = alpha_00, t = beta_00) for fixed marginals
# 3) Test cross-ratio / polynomial witnesses on anti_40_50 and p_diag

suppressPackageStartupMessages({
  library(rcdd)
  library(lpSolve)
})

source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/02_optionA_symmetry_and_qe.R")

# Exact LP test of the RLT / Fréchet-Hoeffding relaxation of (p, alpha, beta, M):
# Variables: r (32), alpha (4), beta (4), M (16) -> 56 vars
# Constraints:
#   T r = p
#   S r - vec(M) = 0
#   sum(alpha) = 1, sum(beta) = 1
#   row sums of M = alpha: sum_j M_{ij} = alpha_i
#   col sums of M = beta : sum_i M_{ij} = beta_j
#   (Optional: McCormick/RLT: M_{ij} >= alpha_i + beta_j - 1, M_{ij} <= alpha_i, M_{ij} <= beta_j)
# Note: row/col sums with M >= 0 ALREADY imply M_{ij} <= alpha_i, M_{ij} <= beta_j, M_{ij} >= alpha_i + beta_j - 1!
# Wait: let's check if ANY distribution failing UC (like anti_40_50 or p_diag) ALREADY fails this pure LP relaxation!
rlt_relaxation_l1 <- function(p) {
  # Vars: r (32), alpha (4), beta (4), M (16), s_pos (8), s_neg (8) -> 72 vars
  obj <- c(rep(0, 56), rep(1, 16))
  # 1) T r - s_pos + s_neg = p (8)
  c1 <- cbind(mats$T, matrix(0, 8, 24), -diag(8), diag(8))
  # 2) S r - M = 0 (16)
  c2 <- cbind(mats$S, matrix(0, 16, 8), -diag(16), matrix(0, 16, 16))
  # 3) sum_j M_{ij} - alpha_i = 0 (4)
  R_M <- matrix(0, 4, 16)
  for (i in 1:4) for (j in 1:4) R_M[i, i + 4L * (j - 1L)] <- 1
  c3 <- cbind(matrix(0, 4, 32), -diag(4), matrix(0, 4, 4), R_M, matrix(0, 4, 16))
  # 4) sum_i M_{ij} - beta_j = 0 (4)
  C_M <- matrix(0, 4, 16)
  for (i in 1:4) for (j in 1:4) C_M[j, i + 4L * (j - 1L)] <- 1
  c4 <- cbind(matrix(0, 4, 32), matrix(0, 4, 4), -diag(4), C_M, matrix(0, 4, 16))
  # 5) sum(alpha) = 1 (1), sum(beta) = 1 (1)
  c5 <- c(rep(0, 32), rep(1, 4), rep(0, 4), rep(0, 16), rep(0, 16))
  c6 <- c(rep(0, 32), rep(0, 4), rep(1, 4), rep(0, 16), rep(0, 16))
  con <- rbind(c1, c2, c3, c4, c5, c6)
  rhs <- c(p, rep(0, 24), 1, 1)
  res <- lp("min", obj, con, rep("=", nrow(con)), rhs)
  res
}

cat("\n=== Testing RLT (coupled marginals without rank-1) LP relaxation ===\n")
p4050 <- c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
cat("RLT L1 on anti_40_50:", rlt_relaxation_l1(p4050)$objval, "\n")
cat("RLT L1 on p_diag    :", rlt_relaxation_l1(p_diag)$objval, "\n")
cat("(0 means the linear RLT relaxation is ALWAYS saturated/feasible because merging latents gives any M!)\n")

# Now test the 2-level INFLATION LP relaxation!
# What is 2-level spiral/ring inflation of UC?
# Take 2 independent copies U1^(1), U1^(2) and 2 independent copies U2^(1), U2^(2)!
# Notice in UC:
#   For ANY fixed distribution on (U1, U2), the joint over (R_Z^(1), R_Z^(2), R_Y^(1), R_Y^(2), X^{11}, X^{12}, X^{21}, X^{22})
#   has:
#   - Marginal of (R_Z^(a), R_Y^(b), X^{ab}) equals the true (rZ, rY, X) distribution for all (a, b) in {1,2}^2!
#   - Symmetry under swapping 1 <-> 2 in U1 (keeps R_Y fixed, swaps R_Z^(1)<->R_Z^(2) and X^{1b}<->X^{2b})!
#   - Symmetry under swapping 1 <-> 2 in U2!
#   WAIT: on the observables, for (a, b) in {1,2}^2, (X^{ab}, Y^{ab}, Z^{ab}) has distribution p,
#   AND when X^{11} = X^{12} = x, Z^{11} = Z^{12}!
#   Let's check how fast a partial inflation LP is:
#   Even smaller: look at the 4x4 matrix M_{ij} = alpha_i * beta_j!
#   Wait: in the 2D coupling space (s = alpha_00, t = beta_00) for FIXED marginals (a0, a1, b0, b1):
#   Let's inspect the exact feasible set in (alpha, beta) for anti_40_50 and nearby anti_44_46!
cat("\n=== Analyzing (alpha_00, beta_00) feasible set for anti_44_46 vs anti_45_45 ===\n")
# Check anti_45_45: p(0,1,0)=0.45, p(0,0,1)=0.05, p(1,1,0)=0.05, p(1,0,1)=0.45
# What are ALL feasible (alpha, beta) for anti_45_45?
# Recall zero diagonal cells force alpha_i * beta_i = 0 for i=1..4!
# Let's optimize min_viol over a 2D grid of marginals or check the Evans interval for anti_40_50:
# For anti_40_50:
#   X=0: p010 = 0.40, p001 = 0.05.
#   X=1: p110 = 0.05, p101 = 0.50.
# Let's check for each pair of valid Evans marginals (abar_0, atilde_0, bbar_0, btilde_0)
# what the minimum cut violation over (s, t) is!
evans_ok_1 <- function(p00, p01, p10, p11, a0, b0) {
  a0 >= 0 && a0 <= 1 && b0 >= 0 && b0 <= 1 &&
    p00 <= a0 * b0 + 1e-12 &&
    p01 <= (1 - a0) * b0 + 1e-12 &&
    p10 <= a0 * (1 - b0) + 1e-12 &&
    p11 <= (1 - a0) * (1 - b0) + 1e-12
}
# Sample valid (a0, a1, b0, b1) from Evans intervals for anti_40_50 and optimize (s, t)
cat("Checking Evans marginal combinations for anti_40_50:\n")
best_viol <- Inf
set.seed(7)
for (k in 1:500) {
  a0 <- runif(1); b0 <- runif(1)
  if (!evans_ok_1(0, 0.05, 0.40, 0, a0, b0)) next
  a1 <- runif(1); b1 <- runif(1)
  if (!evans_ok_1(0, 0.50, 0.05, 0, a1, b1)) next
  # For fixed (a0, a1, b0, b1), s in [max(0, a0+a1-1), min(a0, a1)], t in [max(0, b0+b1-1), min(b0, b1)]
  s_lo <- max(0, a0 + a1 - 1); s_hi <- min(a0, a1)
  t_lo <- max(0, b0 + b1 - 1); t_hi <- min(b0, b1)
  for (s in seq(s_lo, s_hi, length.out = 5)) {
    alpha <- c(s, a1 - s, a0 - s, 1 - a0 - a1 + s)
    for (t in seq(t_lo, t_hi, length.out = 5)) {
      beta <- c(t, b1 - t, b0 - t, 1 - b0 - b1 + t)
      M_vec <- as.numeric(outer(alpha, beta))
      sl <- min(b_vec[mixed_idx] + as.numeric(P_mat[mixed_idx, ] %*% p4050) + as.numeric(M_mat[mixed_idx, ] %*% M_vec))
      if (-sl < best_viol) best_viol <- -sl
    }
  }
}
cat("Min cut violation over sampled Evans marginals & (s, t) grid for anti_40_50:", best_viol, "\n")
