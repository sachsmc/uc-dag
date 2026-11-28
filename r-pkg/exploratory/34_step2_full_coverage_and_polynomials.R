# Step 2c: Systematic closed-form polynomial extraction & coverage test across all 28 Dirichlet(0.12) gaps
# Tests:
#   1) Full Orbit {1, 24} (eliminating (s, t) analytically in closed form -> 4-var (a0, a1, b0, b1))
#   2) Full Orbit {1, 7} (eliminating (s, t) analytically in closed form!)
#   3) Exact closed-form Orbit-{1, 7} quadratic/piecewise inequalities for Gap k=159, k=189, k=247
#   4) Orbit {1, 15, 17} (d175 closed-form 2-var (a0, b0) inequality)
# And measures coverage across the entire 30-gap benchmark!
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/30_step1_pure_algebraic_st.R")

# Recompute orbits cleanly:
perm_p_from_xyz <- function(fx, fy, fz, swap_yz) {
  p <- integer(8)
  for (x in 0:1) for (y in 0:1) for (z in 0:1) {
    nx <- if (fx) 1L - x else x; ny <- if (fy) 1L - y else y; nz <- if (fz) 1L - z else z
    if (swap_yz) { tmp <- ny; ny <- nz; nz <- tmp }
    p[idx_xyz(x, y, z)] <- idx_xyz(nx, ny, nz)
  }; p
}
perm_rf <- function(fx, flip_val) {
  p <- integer(4)
  for (i in 1:4) {
    b0 <- rf_pairs$b0[i]; b1 <- rf_pairs$b1[i]
    if (fx) { tmp <- b0; b0 <- b1; b1 <- tmp }
    if (flip_val) { b0 <- 1L - b0; b1 <- 1L - b1 }
    p[i] <- 1L + b0 + 2L * b1
  }; p
}
perm_M_from <- function(fx, fy, fz, swap_yz) {
  pz <- perm_rf(fx, fz); py <- perm_rf(fx, fy); p <- integer(16)
  for (i in 1:4) for (j in 1:4) {
    ni <- if (swap_yz) py[j] else pz[i]; nj <- if (swap_yz) pz[i] else py[j]
    p[i + 4L * (j - 1L)] <- ni + 4L * (nj - 1L)
  }; p
}
sym_perms <- list()
for (fx in c(F,T)) for (fy in c(F,T)) for (fz in c(F,T)) for (sw in c(F,T))
  sym_perms[[length(sym_perms) + 1L]] <- list(pp = perm_p_from_xyz(fx, fy, fz, sw), pm = perm_M_from(fx, fy, fz, sw))
keys_canon <- sapply(1:nrow(canon_P), function(k) paste(c(canon_P[k, ], canon_M[k, ]), collapse = ","))
oid <- integer(nrow(canon_P))
for (k in 1:nrow(canon_P)) {
  if (oid[k] != 0L) next
  mems <- sort(unique(na.omit(sapply(sym_perms, function(g)
    match(paste(c(canon_P[k, ][order(g$pp)], canon_M[k, ][order(g$pm)]), collapse = ","), keys_canon)))))
  oid[mems] <- max(oid) + 1L
}

# Exact closed-form Orbit-1 + Orbit-7 test WITHOUT (s, t):
# Wait: EVERY Orbit-7 cut has D0 = 0 and depends on ONLY s OR ONLY t!
# Let's verify that in R: for ALL 16 cuts in Orbit 7, check if each cut depends on ONLY s or ONLY t!
rows_o7 <- which(oid == 7)
cat("\n=== Checking (s, t) separation for all 16 cuts in Orbit 7 ===\n")
# At test (a0, a1, b0, b1): B0 = s-coeff, C0 = t-coeff, D0 = st-coeff
a0t <- 0.31; a1t <- 0.43; b0t <- 0.57; b1t <- 0.29
alpha0t <- c(0, a1t, a0t, 1 - a0t - a1t); beta0t <- c(0, b1t, b0t, 1 - b0t - b1t)
B7 <- as.numeric(canon_M[rows_o7, ] %*% as.numeric(outer(v_st, beta0t)))
C7 <- as.numeric(canon_M[rows_o7, ] %*% as.numeric(outer(alpha0t, v_st)))
D7 <- as.numeric(canon_M[rows_o7, ] %*% as.numeric(outer(v_st, v_st)))
cat("Max |D7| in Orbit 7:", max(abs(D7)), "\n")
cat("Any cut in Orbit 7 with BOTH B7!=0 and C7!=0?", any(abs(B7) > 1e-12 & abs(C7) > 1e-12), "\n")
cat("Count s-only cuts in Orbit 7:", sum(abs(B7) > 1e-12), "| t-only cuts in Orbit 7:", sum(abs(C7) > 1e-12), "\n")

# IN FACT, check WHICH of ALL 24 ORBITS have D_k == 0 AND separate s and t completely!
# Remember R/07: 104 cuts have D_k == 0! Which orbits are those?
cat("\n=== Orbits with D_k == 0 (completely decoupled in s and t!) ===\n")
D_all <- as.numeric(canon_M %*% as.numeric(outer(v_st, v_st)))
B_all <- as.numeric(canon_M %*% as.numeric(outer(v_st, beta0t)))
C_all <- as.numeric(canon_M %*% as.numeric(outer(alpha0t, v_st)))
for (o in 1:24) {
  idx_o <- which(oid == o)
  if (all(D_all[idx_o] == 0)) {
    both <- any(abs(B_all[idx_o]) > 1e-12 & abs(C_all[idx_o]) > 1e-12)
    cat(sprintf("Orbit %2d (size %2d): D=0 | s_only=%2d, t_only=%2d, both_s_and_t=%s\n",
                o, length(idx_o), sum(abs(B_all[idx_o]) > 1e-12), sum(abs(C_all[idx_o]) > 1e-12), both))
  }
}
