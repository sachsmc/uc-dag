# NOTE (superseded): membership/coverage conclusions in this exploratory script rest on a
# heuristic search. Certified results: inst/scripts/certify_benchmarks.R. See exploratory/EXPLORATORY.md.
# Step 4A: True exact 4D audit of all 28 benchmark gaps + exact minimal sufficient orbit set!
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/45_step4A_verify_O1_O7_O14.R")

cat("\n=== Exact 4D audit (all 204 cuts, 30 restarts) on ALL 28 gaps ===\n")
true_uc_pass <- sapply(gaps, function(p) uc_4d_verified(p, n_restarts = 30L))
cat("True non-UC gaps (all_204 = FALSE):", sum(!true_uc_pass), "/", length(gaps), "\n")
cat("False Alt-LP alarms (actually UC-realizable!):", paste(names(gaps)[true_uc_pass], collapse=", "), "\n")
true_gaps <- gaps[!true_uc_pass]
cat("True gaps list:", paste(names(true_gaps), collapse=", "), "\n")

# Now test exact 4D feasibility on true_gaps for incremental orbit sets!
# Remember the 9 decoupled orbits: {1, 5, 7, 9, 10, 11, 15, 16, 23} (104 cuts)
dec_orbs <- c(1, 5, 7, 9, 10, 11, 15, 16, 23)
for (nm_set in list(
  list(name = "O1 + O7 (32 cuts)", orbs = c(1, 7)),
  list(name = "O1 + O7 + O24 (34 cuts)", orbs = c(1, 7, 24)),
  list(name = "9 decoupled orbits (104 cuts)", orbs = dec_orbs),
  list(name = "9 decoupled + O24 (106 cuts)", orbs = c(dec_orbs, 24)),
  list(name = "9 decoupled + {24, 17, 14, 21} (126 cuts)", orbs = c(dec_orbs, 24, 17, 14, 21)),
  list(name = "O1 + {2, 5, 6, 7, 13, 17, 24}", orbs = c(1, 2, 5, 6, 7, 13, 17, 24)),
  list(name = "O1 + {2, 5, 6, 7, 13, 14, 17, 21, 24}", orbs = c(1, 2, 5, 6, 7, 13, 14, 17, 21, 24))
)) {
  rows <- which(oid %in% nm_set$orbs)
  pass <- sapply(true_gaps, function(p) uc_4d_verified(p, n_restarts = 20L, cut_rows = rows))
  cat(sprintf("  %-42s: caught %2d / %d  (missed: %s)\n",
              nm_set$name, sum(!pass), length(true_gaps), paste(names(true_gaps)[pass], collapse=",")))
}
