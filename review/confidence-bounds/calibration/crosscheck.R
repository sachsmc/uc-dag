# Does the fast local search (em.c) agree with the package solver? T(d) by bisection on the cut-off, against EM.
# Cases with T(d) near 0 are easy, so most cases are chosen (by EM) to have T(d) between 0.5 and 25.
source("common.R")
set.seed(1)
draws <- list()
while (length(draws) < 120) {
  i <- length(draws) + 1L
  g <- uc_sample_true(1L, alpha_shape = if (i %% 2) 0.2 else 1)
  n <- sample(c(50, 200, 1000), 1L)
  x <- rmultinom(1L, n, g$p)[, 1L]
  d <- round(g$ate + if (i %% 4) runif(1, -0.6, 0.6) else 0, 4)
  if (abs(d) > 0.98) next
  e <- em_T(x, d, nr = 20L)
  if (e > 25 || (i %% 4 && e < 0.5)) next
  draws[[i]] <- list(x = x, n = n, d = d, em = e)
}
one <- function(g) {
  t0 <- proc.time()[[3L]]
  s <- solver_T(g$x, g$d, g$em * 1.5 + 0.5)
  c(em = g$em, quick = em_T(g$x, g$d, nr = 6L), s, sec = proc.time()[[3L]] - t0)
}
r <- do.call(rbind, mc(draws, one))
r <- data.frame(n = sapply(draws, `[[`, "n"), d = sapply(draws, `[[`, "d"), r)
print(round(r, 3), row.names = FALSE)
cat("cases:", nrow(r), "; unfinished bisections (interval [lo, hi] still valid):", sum(r$unfinished), "\n")
cat("EM below the solver's lower end by more than 0.001 (a contradiction):", sum(r$em < r$lo - 1e-3), "\n")
f <- r$unfinished == 0
cat("finished: EM above the solver's upper end by more than 0.03 (EM missed the minimum):", sum(r$em[f] > r$hi[f] + 0.03),
    "with 20 starts,", sum(r$quick[f] > r$hi[f] + 0.03), "with 6 starts, of", sum(f), "\n")
cat("seconds per bisection: median", median(r$sec), ", 90%", quantile(r$sec, .9), ", largest", max(r$sec), "\n")
