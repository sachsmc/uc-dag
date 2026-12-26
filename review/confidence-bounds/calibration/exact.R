# Two families of UC laws for which T(d) has a closed form (calibration.md, Section 2), so that its distribution can be
# summed exactly (in floating point), without a solver.
#
# Family 1. X = Z = 0, Y ~ Bernoulli(q), effect -q. With probability (1 - q)^n every Y is 0, and then T(-q) = -2 n log(1 - q).
# Family 2. X = 0, Y ~ Bernoulli(theta), Z ~ Bernoulli(zeta), independent; effect -theta, the lower end of the identified
# set [-theta, 1 - theta]. T(-theta) = G + 2 n KL(yhat || theta) 1{yhat < theta}, with G the likelihood-ratio statistic for
# independence in the 2 x 2 table of Y and Z. Over the whole identified set, the largest T is G + 2 n KL(yhat || theta).
source("common.R")

kl2 <- function(k, n, q) {                     # 2 n KL of a binomial
  f <- function(a, b) ifelse(a == 0, 0, a * log(a / b))
  2 * (f(k, n * q) + f(n - k, n * (1 - q)))
}
# All 2 x 2 tables with margins a (Y = 1) and b (Z = 1): G and its probability given the margins.
tables <- function(n) {
  key <- expand.grid(b = 0:n, a = 0:n)
  k <- Map(function(a, b) max(0, a + b - n):min(a, b), key$a, key$b)
  len <- lengths(k); k <- unlist(k); a <- rep(key$a, len); b <- rep(key$b, len)
  h <- function(x) ifelse(x == 0, 0, x * log(x))
  G <- 2 * (h(k) + h(a - k) + h(b - k) + h(n - a - b + k) - h(a) - h(b) - h(n - a) - h(n - b) + h(n))
  list(n = n, a = a, b = b, G = pmax(G, 0), w = dhyper(k, a, n - a, b))
}
dist <- function(tb, th, ze, side) {
  L <- kl2(0:tb$n, tb$n, th)
  if (side == "end") L[0:tb$n >= tb$n * th] <- 0
  list(T = tb$G + L[tb$a + 1L], w = tb$w * dbinom(tb$a, tb$n, th) * dbinom(tb$b, tb$n, ze))
}
tail_at <- function(tb, th, ze, crit, side) { d <- dist(tb, th, ze, side); sum(d$w[d$T > crit]) }
q95 <- function(tb, th, ze, side) {
  d <- dist(tb, th, ze, side); o <- order(d$T, decreasing = TRUE)
  d$T[o][which(cumsum(d$w[o]) > 0.05)[1L]]      # the 95% quantile: cut-offs below it undercover
}
worst <- function(tb, f, starts) {
  g <- function(v) f(tb, plogis(v[1L]), plogis(v[2L]))
  s <- apply(starts, 1L, g)
  best <- NULL
  for (i in order(-s)[1:6]) {
    o <- optim(starts[i, ], g, control = list(fnscale = -1, maxit = 80))
    if (is.null(best) || o$value > best$value) best <- o
  }
  c(value = best$value, theta = plogis(best$par[1L]), zeta = plogis(best$par[2L]))
}

cat("Family 1: chance of missing the true effect -q, just above the cut-off c, for every n\n")
for (cc in c(2.71, 3.84, 5.14, 5.98)) cat(sprintf("  c = %.2f: exp(-c / 2) = %.4f\n", cc, exp(-cc / 2)))
cat(sprintf("  a cut-off must be at least -2 log(0.05) = %.4f\n\n", -2 * log(0.05)))

# Check of the closed form of family 2 against EM and the package solver.
set.seed(3)
chk <- t(replicate(12, {
  n <- sample(c(30, 100, 300), 1L); th <- runif(1); ze <- runif(1)
  p <- c((1 - th) * (1 - ze), 0, th * (1 - ze), 0, (1 - th) * ze, 0, th * ze, 0)
  x <- rmultinom(1L, n, p)[, 1L]; y <- x[3L] + x[7L]; z <- x[5L] + x[7L]
  E <- c((n - y) * (n - z), y * (n - z), (n - y) * z, y * z) / n; o <- x[c(1, 3, 5, 7)]
  T <- 2 * sum(ifelse(o > 0, o * log(o / E), 0)) + kl2(y, n, th) * (y < n * th)
  s <- if (T > 0.05) solver_T(x, -th, T + 1) else c(0, NA, 0)
  c(n = n, theta = th, zeta = ze, formula = T, em = em_T(x, -th, nr = 20L), solver_lo = s[[1L]], solver_hi = s[[2L]])
}))
cat("Family 2: closed form against EM and the bisection with the package solver\n"); print(round(chk, 4))

cat("\nFamily 2: worst case over (theta, zeta), a local search from a grid of starts\n")
starts <- as.matrix(expand.grid(qlogis(c(.01, .02, .04, .08, .2, .5)), qlogis(c(.01, .03, .1, .25, .5))))
starts <- rbind(starts, cbind(-starts[, 1L], starts[, 2L]))
jobs <- expand.grid(side = c("end", "set"), n = c(20, 50, 100, 150), stringsAsFactors = FALSE)
r <- mc(split(jobs, seq_len(nrow(jobs))), function(j) {
  tb <- tables(j$n); side <- j$side
  tl <- sapply(c(2.71, 3.84, 5.99, 7.81), function(cc) worst(tb, function(tb, a, b) tail_at(tb, a, b, cc, side), starts)[["value"]])
  w <- worst(tb, function(tb, a, b) q95(tb, a, b, side), starts)
  data.frame(what = if (side == "end") "true effect at an end" else "whole set", n = j$n, miss_2.71 = tl[1L], miss_3.84 = tl[2L],
             miss_5.99 = tl[3L], miss_7.81 = tl[4L], needed = w[[1L]], n_theta = j$n * w[[2L]], n_zeta = j$n * w[[3L]])
})
r <- do.call(rbind, r); r <- r[order(r$what, r$n), ]
print(format(r, digits = 4), row.names = FALSE)
cat("needed: largest 95% quantile found, so any smaller cut-off undercovers at that law\n")
tb <- tables(150)
cat(sprintf("theta = zeta = 1/2, n = 150: chance of missing the end at 2.71: %.4f; 95%% quantile %.2f (large n: %.4f and %.2f)\n",
            tail_at(tb, .5, .5, 2.71, "end"), q95(tb, .5, .5, "end"),
            .5 * pchisq(2.71, 1, lower.tail = FALSE) + .5 * pchisq(2.71, 2, lower.tail = FALSE),
            uniroot(function(c) .5 * pchisq(c, 1, lower.tail = FALSE) + .5 * pchisq(c, 2, lower.tail = FALSE) - .05, c(2, 9))$root))
