# NOTE (superseded): membership/coverage conclusions in this exploratory script rest on a
# heuristic search. Certified results: inst/scripts/certify_benchmarks.R. See exploratory/EXPLORATORY.md.
# Step 4A: Check exact greedy set cover of {1, O_k} across the 28 gaps,
# and inspect why {1, O7} catches 22/28!
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/42_step4A_cover_all_28_gaps.R")

cat("\n=== Exact coverage of {1, O7} + {1, O24} + ... ===\n")
c7  <- pair_mat[, "O7"]
c24 <- pair_mat[, "O24"]
c14 <- pair_mat[, "O14"]
c18 <- pair_mat[, "O18"]
cat("O7 alone       :", sum(c7), "/ 28\n")
cat("O7 | O24       :", sum(c7 | c24), "/ 28; missed:", paste(names(gaps)[!(c7 | c24)], collapse=","), "\n")
cat("O7 | O24 | O14 :", sum(c7 | c24 | c14), "/ 28; missed:", paste(names(gaps)[!(c7 | c24 | c14)], collapse=","), "\n")
cat("O7 | O14 | O18 :", sum(c7 | c14 | c18), "/ 28; missed:", paste(names(gaps)[!(c7 | c14 | c18)], collapse=","), "\n")

# Greedy set cover of the 28 gaps using single extra orbits {1, O_k}:
unc <- rep(TRUE, length(gaps))
chosen <- c()
while (any(unc)) {
  counts <- colSums(pair_mat[unc, , drop = FALSE])
  best_col <- names(which.max(counts))
  if (max(counts) == 0) break
  chosen <- c(chosen, best_col)
  unc <- unc & !pair_mat[, best_col]
}
cat("Greedy single-orbit cover for 28/28:", paste(chosen, collapse = " + "), "\n")
for (ch in chosen) {
  cat(sprintf("  %s catches %d gaps: %s\n", ch, sum(pair_mat[, ch]), paste(names(gaps)[pair_mat[, ch]], collapse=",")))
}

# Now inspect the minimal IIS inside {1, O7} for the 22 gaps caught by {1, O7}!
# Print the 4 cuts of O7 (wait: O7 has 16 cuts! Let's print one representative and see all O7 inequalities in (a0, a1, s, b0, b1, t)!)
cat("\n=== Structure of Orbit 7 (16 cuts) ===\n")
o7_rows <- which(oid == 7L)
cat("O7 cut count:", length(o7_rows), "\n")
# Check exact (s, t)-dependence of all 16 O7 cuts:
for (k in o7_rows[1:4]) {
  M44 <- matrix(canon_M[k, ], 4, 4)
  rf_names <- c("00", "10", "01", "11")
  idx <- which(M44 == 1, arr.ind = TRUE)
  terms <- apply(idx, 1, function(rc) sprintf("a_%s*b_%s", rf_names[rc[1]], rf_names[rc[2]]))
  p_names <- character(8)
  for (x in 0:1) for (y in 0:1) for (z in 0:1) p_names[idx_xyz(x,y,z)] <- sprintf("p%d%d%d", x, y, z)
  cat(sprintf("cut %3d: %s <= %s\n", k, paste(terms, collapse=" + "), paste(p_names[canon_P[k,]==1], collapse=" + ")))
}
