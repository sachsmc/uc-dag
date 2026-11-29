# NOTE (superseded): membership/coverage conclusions in this exploratory script rest on a
# heuristic search. Certified results: inst/scripts/certify_benchmarks.R. See exploratory/EXPLORATORY.md.
# Step 4A final R verification:
# 1) Check exact 4D uc_4d_verified on the 4 non-O7-O24 true gaps (g300, g664, g741, g855)
#    using 9 decoupled + {24, 17, 14, 21} (126 cuts)
# 2) Check false rejections of uc_4d_verified (all 204 cuts) on 2,000 true sparse UC draws!
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/45_step4A_verify_O1_O7_O14.R")

true_gap_names <- c("anti_40_50","p_diag","g159","g189","g218","g247","g266","g275",
                    "g300","g359","g441","g467","g511","g515","g516","g528","g635",
                    "g664","g705","g714","g741","g795","g855","g916","g961","g976")
dec_orbs <- c(1, 5, 7, 9, 10, 11, 15, 16, 23)
rows_126 <- which(oid %in% c(dec_orbs, 24, 17, 14, 21))

cat("\n=== Checking 126-cut subset on the 4 remaining true gaps (g300, g664, g741, g855) ===\n")
for (nm in c("g300", "g664", "g741", "g855")) {
  ok126 <- uc_4d_verified(gaps[[nm]], n_restarts = 25L, cut_rows = rows_126)
  cat(sprintf("  %s on 126 cuts: ok=%s\n", nm, ok126))
}

# Check 500 true sparse UC draws with uc_4d_verified (fast: first check if generator's own (a0,a1,b0,b1) passes, then full uc_4d_verified on 200 draws!)
set.seed(123)
fr_4d <- 0L
for (i in 1:200) {
  if (!uc_4d_verified(uc_draws[[i]], n_restarts = 15L)) fr_4d <- fr_4d + 1L
}
cat(sprintf("uc_4d_verified false rejections on first 200 true sparse UC draws: %d / 200\n", fr_4d))
