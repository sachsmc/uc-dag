# Step 4A (R track):
# 1) Inspect g300's 5-cut IIS {27, 203, 39, 1, 195} in (a0, a1, b0, b1, s, t)
# 2) Derive explicit p-only inequalities for:
#    - g300 ({1, 2, 13, 17})
#    - d175 ({1, 15, 17}) without sqrt/grid
#    - {1, 24} for general eps >= 0
#    - Full-branch k159 ({1, 7}) without grid
# 3) Check combined coverage on the 28-gap benchmark + 0/5000 false rejections!
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/30_step1_pure_algebraic_st.R")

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

# PART 1: Print exact (alpha, beta) matrices for g300's 5-cut IIS {27, 203, 39, 1, 195}!
rf_names <- c("00", "10", "01", "11")
p_names <- character(8)
for (x in 0:1) for (y in 0:1) for (z in 0:1) p_names[idx_xyz(x,y,z)] <- sprintf("p%d%d%d", x, y, z)

cat("=== PART 1: Exact M-matrices for g300 5-cut IIS {27, 203, 39, 1, 195} ===\n")
for (k in c(27, 39, 203, 1, 195)) {
  cat(sprintf("cut %3d (orb %2d): LHS = %s\n", k, oid[k], paste(p_names[canon_P[k, ] == 1], collapse = " + ")))
  M44 <- matrix(canon_M[k, ], 4, 4); rownames(M44) <- paste0("z=", rf_names); colnames(M44) <- paste0("y=", rf_names)
  print(M44)
}

# Also print symbolic bilinear form of cuts 27 and 39 in (a0, a1, s, b0, b1, t)!
# alpha = (s, a1-s, a0-s, 1-a0-a1+s), beta = (t, b1-t, b0-t, 1-b0-b1+t)
# Note:
#   cut 27: z in {00, 01} (so Z(0)=0, weight s + (a0-s) = a0? Wait: print exact!)
#   Let's check analytically:
#   For cut 27, 39: check (A0, B0, C0, D0) symbolically on random (a0, a1, b0, b1)!
cat("\nSymbolic decomposition of cut 27 and cut 39:\n")
for (k in c(27, 39)) {
  M44 <- matrix(canon_M[k, ], 4, 4)
  # Check which entries are 1:
  idx <- which(M44 == 1, arr.ind = TRUE)
  terms <- apply(idx, 1, function(rc) sprintf("a_%s*b_%s", rf_names[rc[1]], rf_names[rc[2]]))
  cat(sprintf("cut %2d RHS = %s\n", k, paste(terms, collapse = " + ")))
}
