# Option A Step 3: Exact 2D (s = alpha_00, t = beta_00) structure & 2-level inflation LP test
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/01_phase1_exploration.R")

# 1. Exact analytical Evans(xi) intervals in b_bar = P*(Y=0) for binary X, Y, Z:
# Returns [b_min, b_max] if non-empty, else NULL
evans_b_interval <- function(p, xi) {
  p00 <- p[idx_xyz(xi, 0L, 0L)]
  p01 <- p[idx_xyz(xi, 0L, 1L)] # y=0, z=1
  p10 <- p[idx_xyz(xi, 1L, 0L)] # y=1, z=0
  p11 <- p[idx_xyz(xi, 1L, 1L)] # y=1, z=1
  # Interval 1: b >= p00 + p01, b <= 1 - (p10 + p11)
  lo <- p00 + p01
  hi <- 1 - p10 - p11
  if (lo > hi + 1e-12) return(NULL)
  # Pair (p00, p11): b^2 - (1 + p00 - p11)*b + p00 <= 0
  disc1 <- (1 + p00 - p11)^2 - 4 * p00
  if (disc1 < -1e-12) return(NULL)
  d1 <- sqrt(max(0, disc1))
  lo <- max(lo, ((1 + p00 - p11) - d1) / 2)
  hi <- min(hi, ((1 + p00 - p11) + d1) / 2)
  # Pair (p01, p10): b^2 - (1 + p01 - p10)*b + p01 <= 0
  disc2 <- (1 + p01 - p10)^2 - 4 * p01
  if (disc2 < -1e-12) return(NULL)
  d2 <- sqrt(max(0, disc2))
  lo <- max(lo, ((1 + p01 - p10) - d2) / 2)
  hi <- min(hi, ((1 + p01 - p10) + d2) / 2)
  if (lo > hi + 1e-12) return(NULL)
  c(lo, hi)
}

cat("\n=== Checking analytical Evans intervals vs optimize() ===\n")
p4050 <- c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
p_diag <- c(0.113468, 0.030549, 3e-06, 0, 6.3e-05, 6e-06, 0.221597, 0.634314)
p_diag <- p_diag / sum(p_diag)
cat("anti_40_50 b0 interval:", evans_b_interval(p4050, 0L), "\n")
cat("anti_40_50 b1 interval:", evans_b_interval(p4050, 1L), "\n")
cat("p_diag b0 interval    :", evans_b_interval(p_diag, 0L), "\n")
cat("p_diag b1 interval    :", evans_b_interval(p_diag, 1L), "\n")

# 2. Check the exact bilinear identity for the anti-diagonal family:
# For p with p000=p011=p100=p111=0 and positive a=p010, b=p001, c=p110, d=p101:
# Notice what happens when we minimize cut violation over (alpha, beta) for a=0.35..0.55!
# Let's print the exact optimal (alpha, beta) and active cuts along the slice!
cat("\n=== Optimal (alpha, beta) along the anti-diagonal slice ===\n")
for (a in c(0.35, 0.40, 0.425, 0.45, 0.475)) {
  d <- 0.90 - a
  pt <- c(0, 0, a, 0.05, 0.05, d, 0, 0)
  res <- uc_altlp(pt, n_restarts = 60L)
  cat(sprintf("a=%.3f d=%.3f | L1=%.6f | alpha=(%s) | beta=(%s)\n",
              a, d, res$min_l1,
              paste(round(res$alpha, 4), collapse=","),
              paste(round(res$beta, 4), collapse=",")))
}

# 3. What about 2-level inflation (or Moment / Cauchy-Schwarz / SOS constraints)?
# Wait: test a 2-copy inflation LP of UC!
# In 2-copy inflation: 2 independent copies of U1 (rZ1, rZ2) and 2 independent copies of U2 (rY1, rY2)?
# No! Even tighter and simpler: a 2-copy inflation over (rZ1, rZ2, rY1, rY2, X11, X12, X21, X22)
# has 4^4 * 2^4 = 256 * 16 = 4096 variables!
# Wait: 4096 variables in an LP with ~40 constraints (4 marginal matches + symmetry under 1<->2)!
# Let's check if 2-copy inflation is fast and whether it rules out anti_40_50 and p_diag!
cat("\n=== Building 2-copy UC inflation LP (4096 vars) ===\n")
t0 <- proc.time()
# Index variables: (iz1, iz2, iy1, iy2, x11, x12, x21, x22) where iz*, iy* in 1..4, x** in 0..1
grid_inf <- expand.grid(iz1=1:4, iz2=1:4, iy1=1:4, iy2=1:4, x11=0:1, x12=0:1, x21=0:1, x22=0:1)
n_var <- nrow(grid_inf)
cat("Inflation vars:", n_var, "\n")

# Symmetries to enforce on distribution P_inf (exact LP equality constraints, or via canonical orbit!):
# Even simpler: instead of 4096 vars with symmetry constraints, collapse by symmetry OR
# enforce:
# 1) sum(P_inf) = 1
# 2) For each (a,b) in {(1,1), (1,2), (2,1), (2,2)}, marginal over (X_ab, Y_ab, Z_ab) = p (32 eqs -> 4*8)
# 3) Symmetry under swapping (iz1 <-> iz2, x11 <-> x21, x12 <-> x22):
#    Instead of enforcing all 4096 eqs, just check if the 4 marginals + key cross-moment projections!
#    Wait: for each pair (iz1, iz2, iy1, iy2) there are 16 x-tuples.
#    Actually, in 2-copy inflation of UC, U1^(1) _|_ U1^(2) _|_ U2^(1) _|_ U2^(2) ALSO means:
#    - P(rZ1, rZ2) = alpha(rZ1)*alpha(rZ2)? No, in linear inflation LP, swapping U1^(1) <-> U1^(2) is linear,
#      AND marginalizing out X_21, X_22 gives independence of (X_11, Y_11, Z_11) and (X_22, Y_22, Z_22)!!
#    HOLD ON! Look at (1,1) and (2,2): they share NO latent variables!!
#    So in ANY true UC model, under 2-copy inflation, (X11, Y11, Z11) _|_ (X22, Y22, Z22)!!
#    That means P_inf(X11, Y11, Z11, X22, Y22, Z22) = p(X11, Y11, Z11) * p(X22, Y22, Z22)!! (64 linear eqs!)
#    AND P_inf(X12, Y12, Z12, X21, Y21, Z21) = p(X12, Y12, Z12) * p(X21, Y21, Z21)!! (64 linear eqs!)
#    AND marginal of each single copy (Xab, Yab, Zab) = p!
#    AND exchanging U1^(1)<->U1^(2) preserves the marginal of (X11, Y11, Z11, X12, Y12, Z12) and (X21, Y21, Z21, X22, Y22, Z22)!
#    Wait: let's test the 64+64=128 product-marginal equations on (11, 22) and (12, 21)!

build_inflation_lp_check <- function(p) {
  # Build sparse constraint matrix for:
  # (A) (X11, Y11, Z11, X22, Y22, Z22) = p * p (64 eqs)
  # (B) (X12, Y12, Z12, X21, Y21, Z21) = p * p (64 eqs)
  # (C) Symmetry of (X11, X12, Z1, Y1, Y2) under U1 swap? Wait: (Z1, Y1, Y2) are hidden, so
  #     observable symmetry: distribution of (X11, Y11, Z11, X12, Y12, Z12) equals (X21, Y21, Z21, X22, Y22, Z22),
  #     AND (X11, Y11, Z11, X21, Y21, Z21) equals (X12, Y12, Z12, X22, Y22, Z22)!
  # Actually wait: under (A) and (B), we don't even need the hidden variables to build the LP in 256/4096 vars:
  # Wait: in (iz1, iz2, iy1, iy2, x11, x12, x21, x22), Z11 = rZ1(x11), Z12 = rZ1(x12), Z21 = rZ2(x21), Z22 = rZ2(x22),
  # Y11 = rY1(x11), Y12 = rY2(x12), Y21 = rY1(x21), Y22 = rY2(x22)!
  z11 <- ifelse(grid_inf$x11 == 0, rf_pairs$b0[grid_inf$iz1], rf_pairs$b1[grid_inf$iz1])
  z12 <- ifelse(grid_inf$x12 == 0, rf_pairs$b0[grid_inf$iz1], rf_pairs$b1[grid_inf$iz1])
  z21 <- ifelse(grid_inf$x21 == 0, rf_pairs$b0[grid_inf$iz2], rf_pairs$b1[grid_inf$iz2])
  z22 <- ifelse(grid_inf$x22 == 0, rf_pairs$b0[grid_inf$iz2], rf_pairs$b1[grid_inf$iz2])
  y11 <- ifelse(grid_inf$x11 == 0, rf_pairs$b0[grid_inf$iy1], rf_pairs$b1[grid_inf$iy1])
  y12 <- ifelse(grid_inf$x12 == 0, rf_pairs$b0[grid_inf$iy2], rf_pairs$b1[grid_inf$iy2])
  y21 <- ifelse(grid_inf$x21 == 0, rf_pairs$b0[grid_inf$iy1], rf_pairs$b1[grid_inf$iy1])
  y22 <- ifelse(grid_inf$x22 == 0, rf_pairs$b0[grid_inf$iy2], rf_pairs$b1[grid_inf$iy2])

  idx11 <- idx_xyz(grid_inf$x11, y11, z11)
  idx22 <- idx_xyz(grid_inf$x22, y22, z22)
  idx12 <- idx_xyz(grid_inf$x12, y12, z12)
  idx21 <- idx_xyz(grid_inf$x21, y21, z21)

  # Map to 64 pairs for (11, 22) and 64 pairs for (12, 21)
  pair_11_22 <- idx11 + 8L * (idx22 - 1L)
  pair_12_21 <- idx12 + 8L * (idx21 - 1L)

  # Also add U1-swap symmetry on (X11, Y11, Z11, X12, Y12, Z12) vs (X21, Y21, Z21, X22, Y22, Z22)
  # Wait: test just (A) + (B) first!
  A_mat <- matrix(0, nrow = 128, ncol = n_var)
  A_mat[cbind(pair_11_22, 1:n_var)] <- 1
  A_mat[cbind(64L + pair_12_21, 1:n_var)] <- 1
  p2 <- as.numeric(outer(p, p))
  rhs <- c(p2, p2)
  # Check LP feasibility with slack: min sum(s+ + s-)
  # Actually, let's just test pure feasibility first (obj = 0):
  res <- lp("min", rep(0, n_var), A_mat, rep("=", 128), rhs)
  res$status
}

cat("2-copy inflation (diagonal independence) status on anti_40_50 (0=feasible, 2=infeasible):",
    build_inflation_lp_check(p4050), "\n")
cat("2-copy inflation (diagonal independence) status on p_diag    (0=feasible, 2=infeasible):",
    build_inflation_lp_check(p_diag), "\n")
cat("Elapsed:", (proc.time() - t0)[3], "sec\n")
