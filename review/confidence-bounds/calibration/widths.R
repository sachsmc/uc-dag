# Width of the sets: the present cut-off ("lr", 15.6), the published finite-sample one ("lr_finite"), a candidate cut-off 8,
# 5.99, 2.71, and the split-sample likelihood ratio (Wasserman, Ramdas and Balakrishnan 2020). All ends come from the package
# solver (outer ends, default precision 0.005 and node limit 4000), on the same samples.
# Split: half of the data (D1) gives an estimate p1 in UC (EM on the counts plus 1/2). An effect d stays if
#   sup over UC laws with effect d of L(p; D0) >= 0.05 L(p1; D0), that is T(d; D0) <= 2 log(20) + LR(p1; D0).
# This is a likelihood region for the other half (D0) with a random cut-off, so the same solver applies.
source("common.R"); source("laws.R")
S <- as.integer(Sys.getenv("UC_S", "30")); cand <- 8
keep <- c("pStar", "two_interval", "near_gap", "p4545", "quarter", "vitA", paste0("uc", 1:6), "X=0, half", "X=0, rare Y")
ends <- function(r) {
  a <- .uc_region_bracket(r, "lower"); if (a$status == "no_compatible_law") return(c(NA, NA, 0, 1))
  b <- .uc_region_bracket(r, "upper"); c(a$outer, b$outer, !(a$complete && b$complete), 0)
}
jobs <- list()
for (n in c(200, 1000, 5000)) for (l in study_laws(n)) if (l$name %in% keep) for (s in seq_len(S)) {
  set.seed(4000 + s)
  y <- sample.int(8L, n, TRUE, l$p); x <- tabulate(y, 8L); x0 <- tabulate(y[seq_len(n / 2)], 8L)
  q <- split_par(em_T(x - x0 + 0.5, NA, nr = 10L, par = TRUE)$par[, 1L])
  cs <- 2 * log(20) + .uc_lr_stat(x0, law_of(q$al, q$be, q$px0))
  m <- list(lr = uc_confidence_region(x), lr_finite = uc_confidence_region(x, method = "lr_finite"), cand = region_at(x, cand),
            c5.99 = region_at(x, 5.99), c2.71 = region_at(x, 2.71), split = region_at(x0, cs))
  for (k in names(m)) jobs <- c(jobs, list(list(law = l$name, n = n, method = k, r = m[[k]], id = range(l$d), s = s, crit = m[[k]]$critical_value)))
}
t0 <- proc.time()[[3L]]
r <- mc(jobs, function(j) {
  t <- system.time(e <- ends(j$r))[[3L]]
  data.frame(law = j$law, n = j$n, method = j$method, s = j$s, crit = j$crit, id_lo = j$id[1L], id_hi = j$id[2L], lo = e[1L], hi = e[2L],
             unfinished = e[3L], rejected = e[4L], sec = t)
})
r <- do.call(rbind, r)
saveRDS(r, "cache/widths.rds")
r$excess <- (r$hi - r$lo) - (r$id_hi - r$id_lo)
r$cover <- r$rejected == 0 & r$lo <= r$id_lo + 1e-6 & r$hi >= r$id_hi - 1e-6
options(width = 170)
M <- unique(r$method); r$method <- factor(r$method, M); r$law <- factor(r$law, unique(r$law))
cat(sprintf("%d samples per law and n; %d sets [%.0f s, solver time %.0f s]\n", S, nrow(r), proc.time()[[3L]] - t0, sum(r$sec)))
cat("Mean width beyond the interval of the identified set (a rejected sample is left out)\n")
for (n in unique(r$n)) {
  a <- with(r[r$n == n, ], tapply(excess, list(law, method), mean, na.rm = TRUE))
  id <- with(r[r$n == n & r$s == 1 & r$method == "lr", ], id_hi - id_lo)
  cat("n =", n, "\n"); print(round(cbind(identified = id, a, "cand/lr" = a[, "cand"] / a[, "lr"], "split/lr" = a[, "split"] / a[, "lr"]), 3))
}
w <- r$hi - r$lo
cat("\nMean over laws and n: width beyond the identified interval, and whole width\n")
print(round(rbind(excess = tapply(r$excess, r$method, mean, na.rm = TRUE), width = tapply(w, r$method, mean, na.rm = TRUE)), 3))
cat("Share of samples whose interval covers the interval of the identified set, over all laws and n\n")
print(round(tapply(r$cover, r$method, mean), 3))
cat("Samples in which the model is rejected\n"); print(tapply(r$rejected, r$method, sum))
cat("Unfinished searches (their ends are still valid, only wider)\n"); print(tapply(r$unfinished, r$method, sum))
cat("Seconds per set: median, 90%, largest\n"); print(round(sapply(split(r$sec, r$method), quantile, c(.5, .9, 1)), 2))
cat("Cut-off of the split method: median", round(median(r$crit[r$method == "split"]), 1), "for half of the data\n\n")

# The gap of the two-interval law: how often is the effect -0.5 ruled out? T(-0.5) by EM, 4000 samples; then the solver on 40.
g <- expand.grid(n = c(500, 1000, 1500, 2000, 3000, 4000, 5000))
v <- do.call(rbind, mc(g$n, function(n) {
  set.seed(9); p <- .pw(.01); s0 <- matrix(near_par(p, -.5), 24L); x <- rmultinom(4000, n, p); t <- em_T(x, -.5, s0, nr = 6L)
  z <- sapply(1:40, function(i) c(above(x[, i], -.5, cand, 2000L), above(x[, i], -.5, 15.6, 2000L)))
  e <- cbind(t[1:40] > cand, t[1:40] > 15.6)
  data.frame(n = n, lr = mean(t > 15.6), cand = mean(t > cand), solver_differs = sum(t(z) != e, na.rm = TRUE), solver_undecided = sum(is.na(z)))
}))
cat("Two-interval law: share of samples in which the effect -0.5 is ruled out\n"); print(v, row.names = FALSE)
