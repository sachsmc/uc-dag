# Option A Step 5: Analyze the (s, t) = (alpha_00, beta_00) bilinear structure across the 24 cut orbits
suppressPackageStartupMessages({
  library(rcdd)
})

source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/04_optionA_canonical_orbits_and_2D.R")

# Under alpha = (s, a1-s, a0-s, 1-a0-a1+s), beta = (t, b1-t, b0-t, 1-b0-b1+t):
# Let v_s = c(1, -1, -1, 1)
v_st <- c(1, -1, -1, 1)

cat("\n=== Coefficient of s*t (D_k) in each of the 24 canonical orbits ===\n")
for (id in seq_along(orbs)) {
  k <- orbs[[id]][1]
  M44 <- matrix(canon_M[k, ], 4, 4)
  D_k <- as.numeric(t(v_st) %*% M44 %*% v_st)
  # Also check if RHS depends ONLY on a0,b0 (X=0 Evans) or ONLY on a1,b1 (X=1 Evans) or BOTH!
  # Row dependence on s: M44 %*% c(1, 0, 0, 0) vs ...
  # Specifically, RHS = f(a0, a1, b0, b1) + s * g_s(b0, b1) + t * g_t(a0, a1) + D_k * s * t
  # Check if g_s == 0 (independent of s) and g_t == 0 (independent of t):
  # g_s(b0, b1) = t(v_st) %*% M44 %*% beta_0(b0, b1) -> depends on s iff t(v_st) %*% M44 != 0!
  dep_s <- any(as.numeric(t(v_st) %*% M44) != 0)
  dep_t <- any(as.numeric(M44 %*% v_st) != 0)
  j <- matched_cut[k]
  u0 <- subsets_4[(j - 1L) %/% 16L + 1L, ]
  u1 <- subsets_4[(j - 1L) %% 16L + 1L, ]
  cat(sprintf("Orbit %2d (size %2d, |U0|=%d, |U1|=%d): D_k = %2d | dep_s=%5s, dep_t=%5s\n",
              id, length(orbs[[id]]), sum(u0), sum(u1), D_k, dep_s, dep_t))
}
