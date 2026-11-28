# NOTE (superseded): membership/coverage conclusions in this exploratory script rest on a
# heuristic search. Certified results: inst/scripts/certify_benchmarks.R. See exploratory/EXPLORATORY.md.
# Step 4A: Inspect Orbit 14 + test exact (s,t)-eliminated {1, O7} and {1, O14} formulas!
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/43_step4A_orbit7_and_24_complete.R")

cat("\n=== Structure of Orbit 14 ===\n")
o14_rows <- which(oid == 14L)
cat("O14 cut count:", length(o14_rows), "\n")
rf_names <- c("00", "10", "01", "11")
p_names <- character(8)
for (x in 0:1) for (y in 0:1) for (z in 0:1) p_names[idx_xyz(x,y,z)] <- sprintf("p%d%d%d", x, y, z)
for (k in o14_rows[1:4]) {
  M44 <- matrix(canon_M[k, ], 4, 4)
  idx <- which(M44 == 1, arr.ind = TRUE)
  terms <- apply(idx, 1, function(rc) sprintf("a_%s*b_%s", rf_names[rc[1]], rf_names[rc[2]]))
  cat(sprintf("cut %3d: %s <= %s\n", k, paste(terms, collapse=" + "), paste(p_names[canon_P[k,]==1], collapse=" + ")))
}

# Check D0 (s*t coefficient) of O14 cuts!
D_o14 <- as.numeric(canon_M[o14_rows, ] %*% as.numeric(outer(v_st, v_st)))
cat("O14 D0 (s*t coeffs):", D_o14, "\n")

# Now check ALL 4-branch {1, O7} pure p-only bounds (without assuming p101 > 0.5)!
# Wait: remember in O7, EVERY single cut of O7 has D0 = 0 and separates s from t!
# Specifically, every s-cut of O7 has the form:
#   one of {s*b1 + (a0-s)*(1-b1), (a0-s)*b1 + s*(1-b1), ...} <= U_j!
# Look at all 8 s-cuts of O7: let's print their exact symbolic forms!
cat("\n=== All 16 cuts of Orbit 7 in (a0, a1, s, b0, b1, t) ===\n")
o7_rows <- which(oid == 7L)
for (k in o7_rows) {
  A0 <- sum(canon_M[k, ] * as.numeric(outer(c(0,1,0,-1), c(0,1,0,-1)))) # just check coeff of s and t
  Bs <- as.numeric(canon_M[k, ] %*% as.numeric(outer(v_st, c(0, 0.3, 0.7, 0)))) # nonzero if s appears
  Ct <- as.numeric(canon_M[k, ] %*% as.numeric(outer(c(0, 0.3, 0.7, 0), v_st))) # nonzero if t appears
  M44 <- matrix(canon_M[k, ], 4, 4)
  idx <- which(M44 == 1, arr.ind = TRUE)
  terms <- apply(idx, 1, function(rc) sprintf("a_%s*b_%s", rf_names[rc[1]], rf_names[rc[2]]))
  cat(sprintf("cut %3d (has_s=%d, has_t=%d): %s <= %s\n",
              k, as.integer(abs(Bs)>1e-9), as.integer(abs(Ct)>1e-9),
              paste(terms, collapse=" + "), paste(p_names[canon_P[k,]==1], collapse=" + ")))
}

# Check how many gaps of the 28 are caught by:
#   (A) JUST cut 141 + cut 143 + Orbit 1 (under ALL 16 symmetries, with NO p101>0.5 restriction, solving exact 2D (a1, b1) vs pure p-only)!
#   (B) ALL 16 O7 cuts + Orbit 1 (i.e., checking exact_st_algebraic on {1, O7} only for 2D/4D)!
cat("\n=== Checking which of the 6 non-O7 gaps are caught by O14's exact (s,t) cuts ===\n")
non_o7 <- names(gaps)[!pair_mat[, "O7"]]
cat("Non-O7 gaps (6):", paste(non_o7, collapse=", "), "\n")
# Print minimal IIS size in {O1, O14} for g300, g335, g483, g664, g741, g855!
for (nm in non_o7) {
  p <- gaps[[nm]]
  rows_1_14 <- which(oid %in% c(1L, 14L))
  # Greedy shrink to minimal IIS:
  cur <- rows_1_14
  for (r in rows_1_14) {
    cand <- setdiff(cur, r)
    if (is_infeas(p, cand, 1e-5)) cur <- cand
  }
  cat(sprintf("  %s minimal {1, O14} IIS (%d cuts): %s (orbs: %s)\n",
              nm, length(cur), paste(cur, collapse=","), paste(oid[cur], collapse=",")))
}
