suppressMessages(pkgload::load_all("../../../r-pkg", quiet = TRUE))
within <- function(e, b) any(b$set[, 1] - 1e-7 <= e & e <= b$set[, 2] + 1e-7)
one <- function(p, ate, n, kind) {
  x <- rmultinom(1, n, p)[, 1]
  b <- uc_ate_confint(x, time_limit = 60)
  covered <- .uc_region_contains(b$region, p)
  # Effects that the older solver finds feasible for p = phat
  ph <- x / n
  g <- suppressWarnings(uc_ate_bounds(ph, grid_n = 11L, gap_tol = 1e-3, max_nodes = 300L, time_limit = 60))
  e <- g$grid[which(g$feasible)]
  data.frame(kind, n, status = b$status, complete = b$complete, gaps = nrow(b$gaps), covered,
             truth_missed = covered && !(b$status != "model_rejected" && within(ate, b)),
             feasible = length(e), feasible_missed = sum(!vapply(e, within, NA, b = b)))
}
two <- c(.01, .01, .44, .04, .04, .44, .01, .01)
r0 <- uc_confidence_region(2000 * two)
f <- function(i) {
  set.seed(i)
  if (i %% 3) {
    d <- uc_sample_true(1, alpha_shape = c(.3, 1)[i %% 3], seed = i)
    return(one(d$p, uc_ate_from_beta(d$beta), sample(c(50, 200, 1000, 5000), 1), "random"))
  }
  # A law of the model near the two-interval example, with a given effect
  a <- runif(1, -.85, .02)
  w <- .uc_region_bracket(r0, ate_range = a + c(0, .02))$witness
  if (is.null(w)) return(NULL)
  one(w$law, w$ate, sample(c(3000, 6000, 12000), 1), "near two intervals")
}
L <- parallel::mclapply(1:360, f, mc.cores = 8, mc.preschedule = FALSE)
cat("errors:", sum(vapply(L, inherits, NA, "try-error")), " no witness:", sum(vapply(L, is.null, NA)), "\n")
D <- do.call(rbind, L[!vapply(L, inherits, NA, "try-error")])
D$cases <- 1; D$with_gap <- D$gaps > 0
print(aggregate(cbind(cases, complete, with_gap, covered, truth_missed, feasible, feasible_missed) ~ kind, D, sum), row.names = FALSE)
print(table(D$kind, D$status)); print(D[D$truth_missed | D$feasible_missed > 0, ])
