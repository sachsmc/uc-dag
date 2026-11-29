# Option A Step 4:
# Full 2-copy inflation LP (with copy-swap symmetries) on anti_40_50 and p_diag
suppressPackageStartupMessages({
  library(lpSolve)
})

source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/01_phase1_exploration.R")

p4050 <- c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
p_diag <- c(0.113468, 0.030549, 3e-06, 0, 6.3e-05, 6e-06, 0.221597, 0.634314)
p_diag <- p_diag / sum(p_diag)

# Full 2-copy inflation LP:
# Variables: P_inf(iz1, iz2, iy1, iy2, x11, x12, x21, x22) >= 0 (4096 vars)
# Constraints:
#  1) Diagonal marginals: P(11, 22) = p * p (64 eqs) and P(12, 21) = p * p (64 eqs)
#  2) U1-swap symmetry on observables (11, 12) == (21, 22) (64 eqs)
#  3) U2-swap symmetry on observables (11, 21) == (12, 22) (64 eqs)
#  4) Full diagonal-pair symmetry (11, 22) == (22, 11) is automatic from p*p,
#     plus U1-swap on (rZ1, rZ2) or joint observable (11,12,21) == (21,22,11) (512 eqs)?
#     Wait: even stronger! In 2-copy inflation, the distribution of ALL 4 observables
#     (X11,Y11,Z11, X12,Y12,Z12, X21,Y21,Z21, X22,Y22,Z22) is invariant under
#     swapping U1^(1)<->U1^(2) AND invariant under swapping U2^(1)<->U2^(2)!
#     Wait: let's enforce observable symmetry on triples/pairs first, and also check
#     the exact algebraic form of the bilinear 2x2 problem on anti_40_50!

grid_inf <- expand.grid(iz1=1:4, iz2=1:4, iy1=1:4, iy2=1:4, x11=0:1, x12=0:1, x21=0:1, x22=0:1)
n_var <- nrow(grid_inf)

z11 <- ifelse(grid_inf$x11 == 0, rf_pairs$b0[grid_inf$iz1], rf_pairs$b1[grid_inf$iz1])
z12 <- ifelse(grid_inf$x12 == 0, rf_pairs$b0[grid_inf$iz1], rf_pairs$b1[grid_inf$iz1])
z21 <- ifelse(grid_inf$x21 == 0, rf_pairs$b0[grid_inf$iz2], rf_pairs$b1[grid_inf$iz2])
z22 <- ifelse(grid_inf$x22 == 0, rf_pairs$b0[grid_inf$iz2], rf_pairs$b1[grid_inf$iz2])
y11 <- ifelse(grid_inf$x11 == 0, rf_pairs$b0[grid_inf$iy1], rf_pairs$b1[grid_inf$iy1])
y12 <- ifelse(grid_inf$x12 == 0, rf_pairs$b0[grid_inf$iy2], rf_pairs$b1[grid_inf$iy2])
y21 <- ifelse(grid_inf$x21 == 0, rf_pairs$b0[grid_inf$iy1], rf_pairs$b1[grid_inf$iy1])
y22 <- ifelse(grid_inf$x22 == 0, rf_pairs$b0[grid_inf$iy2], rf_pairs$b1[grid_inf$iy2])

idx11 <- idx_xyz(grid_inf$x11, y11, z11)
idx12 <- idx_xyz(grid_inf$x12, y12, z12)
idx21 <- idx_xyz(grid_inf$x21, y21, z21)
idx22 <- idx_xyz(grid_inf$x22, y22, z22)

# Build symmetry constraints:
# Row symmetry: P(idx11, idx12) - P(idx21, idx22) = 0 (64 eqs)
# Col symmetry: P(idx11, idx21) - P(idx12, idx22) = 0 (64 eqs)
# Wait: also hidden-level swap symmetry! In 2-copy inflation of (rZ1, rZ2, rY1, rY2, X**):
# Under U1-swap: (iz1, iz2, iy1, iy2, x11, x12, x21, x22) -> (iz2, iz1, iy1, iy2, x21, x22, x11, x12)
# Under U2-swap: (iz1, iz2, iy1, iy2, x11, x12, x21, x22) -> (iz1, iz2, iy2, iy1, x12, x11, x22, x21)
#Wait: enforcing P_inf invariant under U1-swap and U2-swap reduces 4096 variables directly to orbits (~1056 vars)
# AND gives the FULL 2-copy inflation polytope! Let's collapse by the 4-element swap group {id, s1, s2, s1*s2}!
encode_state <- function(iz1, iz2, iy1, iy2, x11, x12, x21, x22) {
  1L + (iz1-1L) + 4L*(iz2-1L) + 16L*(iy1-1L) + 64L*(iy2-1L) +
    256L*(x11 + 2L*x12 + 4L*x21 + 8L*x22)
}
s1_map <- with(grid_inf, encode_state(iz2, iz1, iy1, iy2, x21, x22, x11, x12))
s2_map <- with(grid_inf, encode_state(iz1, iz2, iy2, iy1, x12, x11, x22, x21))
s12_map <- with(grid_inf, encode_state(iz2, iz1, iy2, iy1, x22, x21, x12, x11))

orb_key <- pmin(1:n_var, s1_map, s2_map, s12_map)
uniq_orbs <- sort(unique(orb_key))
orb_idx <- match(orb_key, uniq_orbs)
n_orb <- length(uniq_orbs)
cat("2-copy inflation orbit-reduced vars:", n_orb, "\n")

#Wait: also in 2-copy inflation: (rZ1, rY1, X11) _|_ (rZ2, rY2, X22), i.e.
# P_inf(iz1, iy1, x11, iz2, iy2, x22) = ...? No, that's quadratic in r.
# What IS linear in P_inf besides (idx11, idx22) = p*p and (idx12, idx21) = p*p?
# In 2-copy inflation, swapping (iz1, iy1) independently? Wait: we only know (X11,Y11,Z11) _|_ (X22,Y22,Z22),
# AND we already enforced U1-swap and U2-swap on P_inf!
#Wait: what about (rZ1, rZ2) vs (rY1, rY2)? They are symmetric, AND notice:
# for fixed (iz1, iz2, iy1, iy2), the marginal of (iz1, iz2, iy1, iy2) is alpha(iz1)alpha(iz2)beta(iy1)beta(iy2) -> still quadratic!
# Wait: let's test the orbit-reduced LP with (11,22) = p*p and (12,21) = p*p (and check (11,12) = (21,22) automatically satisfied)!
A_orb <- matrix(0, nrow = 128, ncol = n_orb)
pair_11_22 <- idx11 + 8L * (idx22 - 1L)
pair_12_21 <- idx12 + 8L * (idx21 - 1L)
for (v in 1:n_var) {
  A_orb[pair_11_22[v], orb_idx[v]] <- A_orb[pair_11_22[v], orb_idx[v]] + 1
  A_orb[64L + pair_12_21[v], orb_idx[v]] <- A_orb[64L + pair_12_21[v], orb_idx[v]] + 1
}

check_inf2 <- function(p) {
  p2 <- as.numeric(outer(p, p))
  res <- lp("min", rep(0, n_orb), A_orb, rep("=", 128), c(p2, p2))
  res$status
}

cat("Orbit-reduced 2-copy inflation on anti_40_50 (0=feas, 2=infeas):", check_inf2(p4050), "\n")
cat("Orbit-reduced 2-copy inflation on p_diag    (0=feas, 2=infeas):", check_inf2(p_diag), "\n")
