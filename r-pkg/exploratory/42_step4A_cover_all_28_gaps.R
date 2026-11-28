# NOTE (superseded): membership/coverage conclusions in this exploratory script rest on a
# heuristic search. Certified results: inst/scripts/certify_benchmarks.R. See exploratory/EXPLORATORY.md.
# Step 4A (R track): Complete taxonomy + pure p-only coverage of ALL 28 benchmark gaps!
# Let's check for each of the 28 gaps:
#  1) Which minimal IIS orbit-signatures appear across all 28 gaps?
#  2) Derive explicit p-only inequalities for:
#     - Orbit {1, 24} general (eps >= 0) envelope
#     - Orbit {1, 7} (full k159 4-branch algebraic formula, no grid!)
#     - Orbit {1, 15, 17} (d175 algebraic formula, no grid!)
#     - Orbit {1, 2, 13, 17} (g300 algebraic formula)
#  3) Measure combined catch rate out of 28 + false rejections out of 5,000 true UC draws!
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/41_step4A_complete_library.R")

# Recompute orbit IDs from R/35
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

# 1) Check each gap against small orbit-subsets {1, k} and {1, k1, k2}:
cat("\n=== Pairwise {1, orb} feasibility across all 28 gaps ===\n")
orb_ids <- sort(unique(oid))
pair_mat <- matrix(FALSE, nrow = length(gaps), ncol = length(orb_ids))
rownames(pair_mat) <- names(gaps); colnames(pair_mat) <- paste0("O", orb_ids)
rows_O1 <- which(oid == 1L)
for (j in seq_along(orb_ids)) {
  oj <- orb_ids[j]
  if (oj == 1L) next
  rows_sub <- which(oid %in% c(1L, oj))
  pair_mat[, j] <- sapply(gaps, function(p) is_infeas(p, rows_sub, 1e-5))
}
cat("Gaps caught by a SINGLE extra orbit {1, O_k}:\n")
print(colSums(pair_mat)[colSums(pair_mat) > 0])
cat("Gaps caught by >=1 single extra orbit:", sum(rowSums(pair_mat) > 0), "/", length(gaps), "\n")
cat("Gaps needing >=2 extra orbits:", paste(names(gaps)[rowSums(pair_mat) == 0], collapse = ", "), "\n")

# 2) Test analytic pure p-only bounds for:
# (a) Orbit {1, 24} general eps >= 0 (exact 1-cut/2-cut envelope):
#     Remember Orbit 24 gives:
#       S_diag := p000 + p011 + p100 + p111 >= sum_r alpha(r) * beta(r)
#       S_anti := p010 + p001 + p110 + p101 >= sum_r alpha(r) * beta(!r)
#     Look at the algebraic identity:
#       1 - S_anti = S_diag!
#       And for any fixed (a0, a1, b0, b1):
#         sum_r alpha(r) beta(r) = s*t + (a1-s)*(b1-t) + (a0-s)*(b0-t) + (1-a0-a1+s)*(1-b0-b1+t)
#         = (1 - a0 - a1)*(1 - b0 - b1) + a0*b0 + a1*b1 + s*(2*b0+2*b1-2) + t*(2*a0+2*a1-2) + 4*s*t?
#         Wait: let's expand!
#         (s)*(t) + (a1-s)*(b1-t) + (a0-s)*(b0-t) + (1-a0-a1+s)*(1-b0-b1+t)
#         = (1 - a0 - a1)*(1 - b0 - b1) + a0*b0 + a1*b1 + (2 - 2*b0 - 2*b1?):
#           coeff of s: t - (b1-t) - (b0-t) + (1-b0-b1+t) = 1 - b0 - b1 + 4*t - ... wait:
#           let's write it cleanly in (u, v) where u = alpha00 + alpha11 = 1 - a0 - a1 + 2s, v = beta00 + beta11 = 1 - b0 - b1 + 2t!
#           NO! Even simpler:
#           For any (a0, a1, b0, b1) in Evans box, the minimum of sum_r alpha(r)*beta(r) over valid (s,t)
#           is ALWAYS achieved at one of the 4 extreme corners (s in {s_lo, s_hi}, t in {t_lo, t_hi})!
#           AND when we maximize over (a0, a1, b0, b1) in the Evans box? No — we want a PURE p-only inequality!
#           Look at the Cauchy-Schwarz / marginal inequality on {010, 001, 110, 101}:
#           When X=0 has p010, p001 and X=1 has p110, p101:
#             a0*(1-b0) >= p010, (1-a0)*b0 >= p001  =>  a0 in [a0_lo, a0_hi], b0 in [b0_lo, b0_hi]
#             a1*(1-b1) >= p110, (1-a1)*b1 >= p101  =>  a1 in [a1_lo, a1_hi], b1 in [b1_lo, b1_hi]
#           WAIT A SECOND!
#           Remember in R/17: on the anti-diagonal face (S_diag = 0),
#             for alpha*beta = 0 componentwise, EITHER:
#               (i) alpha has support on {01, 10} (so a0 + a1 = 1) and beta on {00, 11}, OR
#               (ii) alpha has support on {00, 11} (so a0 = a1) and beta on {01, 10}, OR ...
#           What if we test the EXACT 4-corner {1, 24} analytical formula? Wait: check how many of the 28 gaps
#           are caught by {1, 24} first! (Printed above!)
