# Family 2 of exact.R for large n with n * theta = lambda fixed (Y = 1 is rare): the counts of Y = 1 are Poisson(lambda),
# split over Z by independent draws with chance zeta, and zeta is known from the many other observations. Then
# T(-theta) = 2 A KL(split || zeta) + 2 (A log(A / lambda) - A + lambda) 1{A < lambda}; without the indicator for the whole set.
# Sums over all outcomes in floating point (the far tail of the Poisson is dropped).
pois <- function(lam, ze, side) {
  top <- ceiling(lam + 12 * sqrt(lam) + 25)
  a <- rep(0:top, 1:(top + 1)); k <- sequence(1:(top + 1)) - 1
  h <- function(x, y) ifelse(x == 0, 0, x * log(x / y))
  L <- 2 * (h(a, lam) - a + lam); if (side == "end") L[a >= lam] <- 0
  list(T = 2 * (h(k, a * ze) + h(a - k, a * (1 - ze))) + L, w = dpois(a, lam) * dbinom(k, a, ze))
}
q95 <- function(lam, ze, side) { d <- pois(lam, ze, side); o <- order(-d$T); d$T[o][which(cumsum(d$w[o]) > 0.05)[1L]] }
miss <- function(lam, ze, side, cc) { d <- pois(lam, ze, side); sum(d$w[d$T > cc]) }
g <- expand.grid(lam = c(seq(0.5, 12, by = 0.05), 20, 40), ze = seq(0.02, 0.5, by = 0.01))
for (side in c("end", "set")) {
  v <- mapply(q95, g$lam, g$ze, side); i <- which.max(v)
  o <- optim(c(g$lam[i], g$ze[i]), function(z) if (z[1L] <= 0 || z[2L] <= 0 || z[2L] >= 1) 0 else -q95(z[1L], z[2L], side))
  cat(sprintf("%s: largest 95%% quantile %.3f at lambda = %.3f, zeta = %.3f\n",
              if (side == "end") "true effect at an end" else "whole set", -o$value, o$par[1L], o$par[2L]))
  for (cc in c(2.71, 3.84, 5.99, 7.81, 8, 8.5, 15.6)) {
    m <- mapply(miss, g$lam, g$ze, side, cc); j <- which.max(m)
    cat(sprintf("  largest chance of missing at %.2f: %.4f (lambda = %.2f, zeta = %.2f)\n", cc, m[j], g$lam[j], g$ze[j]))
  }
}
cat("The quantiles for lambda = 120, zeta = 0.5:", q95(120, .5, "end"), q95(120, .5, "set"), "(Gaussian limits 5.14 and 5.99)\n")
