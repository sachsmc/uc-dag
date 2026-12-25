# Critical values for n * KL(phat || p), k = 8 cells: chi-square/2 against the Guo-Richardson (2021, Thm 2) bound,
# and a Monte Carlo check of both at a few laws.
logG <- function(lam, n, k) { m <- 0:n; lt <- lgamma(n + 1) - m * log(n) - lgamma(n - m + 1) + lchoose(m + k - 2, k - 2) + m * log(lam)
  a <- max(lt); a + log(sum(exp(lt - a))) }
tail_bound <- function(t, n, k) min(0, optimize(function(l) -l * t + logG(l, n, k), c(1e-6, 1 - 1e-9), tol = 1e-10)$objective)
crit <- function(n, k = 8, alpha = .05) uniroot(function(t) tail_bound(t, n, k) - log(alpha), c(k - 1, 60))$root
laws <- list(pStar = c(.36, .01, .09, .04, .04, .09, .01, .36), two_int = c(.01, .01, .44, .04, .04, .44, .01, .01), p4545 = c(0, 0, .45, .05, .05, .45, 0, 0))
set.seed(1)
for (n in c(100, 200, 500, 1000, 5000, 23682)) {
  t <- crit(n); cat(sprintf("n %6d  finite-sample %.2f  chi2/2 %.2f  sqrt ratio %.2f |", n, t, qchisq(.95, 7) / 2, sqrt(2 * t / qchisq(.95, 7))))
  for (l in names(laws)) { p <- laws[[l]]; x <- rmultinom(2e4, n, p); q <- x / n
    s <- colSums(ifelse(x > 0, x * log(q / p), 0)); cat(sprintf(" %s cover chi2 %.3f fs %.4f;", l, mean(s <= qchisq(.95, 7) / 2), mean(s <= t))) }
  cat("\n")
}
