# Family 2 of exact.R at any n, by simulation of the closed form: the largest chance of missing at a cut-off of 8, over
# lambda = n * theta (zeta = 1/2). It is the benchmark for search-candidate.R: that search should not do worse than this.
source("common.R")
kl2 <- function(k, n, q) { f <- function(a, b) ifelse(a == 0, 0, a * log(a / b)); 2 * (f(k, n * q) + f(n - k, n * (1 - q))) }
h <- function(x) ifelse(x == 0, 0, x * log(x))
R <- 4e5
job <- expand.grid(n = c(50, 200, 1000, 5000, 100000), lam = seq(3, 12, by = 0.05))
r <- mc(split(job, seq_len(nrow(job))), function(j) {
  n <- j$n; th <- j$lam / n; set.seed(round(100 * j$lam))
  a <- rbinom(R, n, th); k <- rbinom(R, a, .5); b <- k + rbinom(R, n - a, .5)
  G <- 2 * (h(k) + h(a - k) + h(b - k) + h(n - a - b + k) - h(a) - h(b) - h(n - a) - h(n - b) + h(n)); L <- kl2(a, n, th)
  data.frame(j, own = mean(G + L * (a < n * th) > 8 + 1e-9), set = mean(G + L > 8 + 1e-9))
})
r <- do.call(rbind, r)
for (n in unique(r$n)) { q <- r[r$n == n, ]; i <- which.max(q$own); s <- which.max(q$set)
  cat(sprintf("n = %d: true effect at the end missed %.4f (lambda = %.2f); part of the identified set %.4f (lambda = %.2f)\n", n, q$own[i], q$lam[i], q$set[s], q$lam[s])) }
cat("standard error of one share:", signif(sqrt(.04 * .96 / R), 1), "; the largest of 181 is slightly too high\n")
