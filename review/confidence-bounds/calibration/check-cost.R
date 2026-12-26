# 1. The model check with a smaller cut-off: share of samples in which no UC law is in the region. The statistic is
# T_free = min over all UC laws of LR(p) <= T(d) for every d, so a cut-off that is valid for T(true effect) is valid here.
# 2. Computing time: one T(d) by EM and one decision T(d) > 8 by the package solver, and what resampling would need.
source("common.R"); source("laws.R")
R <- 10000
out <- list(bad = c(0, 0, .40, .05, .05, .50, 0, 0), pStar = c(.36, .01, .09, .04, .04, .09, .01, .36), p4545 = .pw(0),
            "X=0, rare Y" = NULL)
cat("Share of samples in which the model is rejected (EM,", R, "samples); the first law is not in UC\n")
job <- expand.grid(law = names(out)[1:3], n = c(200, 1000, 3000, 10000), stringsAsFactors = FALSE)
job <- rbind(job, data.frame(law = "X=0, rare Y", n = c(200, 1000, 3000, 10000)))
v <- mc(seq_len(nrow(job)), function(i) {
  set.seed(i); n <- job$n[i]; p <- if (job$law[i] == "X=0, rare Y") .cells_law(7.4 / n, .5) else out[[job$law[i]]]
  t <- em_T(rmultinom(R, n, p), NA, nr = 8L); c(cut_8 = mean(t > 8), cut_14.07 = mean(t > 14.07), cut_15.6 = mean(t > 15.6))
})
print(cbind(job, do.call(rbind, v)), row.names = FALSE)

L <- study_laws(1000); L <- L[!sapply(L, `[[`, "name") %in% c("X=Z=0, rare Y")]
em <- sv <- NULL
for (l in L) {
  set.seed(1); x <- rmultinom(500, 1000, l$p); d <- l$d[1L]
  em <- c(em, system.time(em_T(x, d, nr = 6L))[[3L]] / 500)
  sv <- c(sv, system.time(for (i in 1:3) above(x[, i], d, 8))[[3L]] / 3)
}
cat("\nSeconds, one core, n = 1000, at one effect per law: EM (6 starts), median", signif(median(em), 2), ", largest", signif(max(em), 2),
    "; one yes/no decision by the solver, median", signif(median(sv), 2), ", largest", signif(max(sv), 2), "\n")
grid <- 100; B <- 200
cat(sprintf("A cut-off by resampling at each of %d effects with %d resamples: %.0f s with EM; with the solver, if one T(d) takes 8 decisions, %.1f core-hours\n",
            grid, B, grid * B * median(em), grid * B * 8 * median(sv) / 3600))

# 3. Vitamin A proportions with n = 23,682 (an illustration: the trial randomized villages, see ASSESSMENT.md)
x <- round(23682 * .sim$law_p$vitA)
cat("\nVitamin A proportions, n =", sum(x), "\n")
for (cc in c(uc_confidence_region(x)$critical_value, 8)) {
  r <- region_at(x, cc); cat(sprintf("  cut-off %.2f: [%.3f, %.3f]\n", cc, .uc_region_bracket(r, "lower")$outer, .uc_region_bracket(r, "upper")$outer))
}
