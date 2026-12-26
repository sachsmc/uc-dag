# Resampling cut-offs for T(d) at a fixed effect d (level 95%), n = 1000: share of samples in which a true effect is missed.
# subsample: 95% quantile of T(d) over 200 subsamples of size b, drawn without replacement, b = 100 or 250.
# bootstrap: 95% quantile of T(d) over 200 samples from the law with effect d that fits the data best (EM).
# Part 2 screens the bootstrap at many laws: random ones and the winners of search.R.
source("common.R"); source("laws.R")
n <- 1000; B <- 200
tie <- 1e-3                                                # EM values are not exact: a smaller excess is a tie
sub <- function(x, b) {                                    # B subsamples of the table x, as columns
  i <- rep(1:8, x); vapply(1:B, function(k) tabulate(i[sample.int(n, b)], 8L) + 0, numeric(8))
}
rej <- function(x, d, s0, boot = TRUE, subs = c(100, 250), B = 200) {
  f <- em_T(x, d, s0, nr = 6L, par = TRUE); t <- f$T
  q <- function(v) sort(v)[ceiling(0.95 * (length(v) + 1))]
  out <- c(plain = t > 2.71)
  for (b in subs) out <- c(out, t > q(em_T(sub(x, b), d, s0, nr = 2L, tol = 1e-5)) + tie)
  if (boot) {
    if (t < 1e-3) out <- c(out, FALSE) else {              # T = 0 is never above the cut-off
      l <- split_par(f$par[, 1L]); p <- law_of(l$al, l$be, l$px0)
      out <- c(out, t > q(em_T(rmultinom(B, sum(x), p), d, cbind(f$par, s0), nr = 2L, tol = 1e-5)) + tie)
    }
  }
  out
}
R <- 1500
L <- c(study_laws(n), list(list(name = "X=Z=0, very rare Y", p = .cells_law(.05 / n, 0), d = -.05 / n, what = "end"),
                           list(name = "X=Z=0, rare Y (3)", p = .cells_law(3 / n, 0), d = -3 / n, what = "end")))
jobs <- list()
for (l in L) for (e in seq_along(l$d)) for (k in 1:10) jobs <- c(jobs, list(list(name = l$name, p = l$p, d = l$d[e], what = l$what[e], k = k)))
t0 <- proc.time()[[3L]]
r <- mc(jobs, function(j) {
  set.seed(500 + j$k); s0 <- matrix(near_par(j$p, j$d), 24L)
  a <- rowMeans(apply(rmultinom(R / 10, n, j$p), 2L, rej, d = j$d, s0 = s0))
  data.frame(law = j$name, d = round(j$d, 5), what = j$what, t(a))
})
r <- do.call(rbind, r); names(r)[4:7] <- c("chisq_2.71", "subsample_100", "subsample_250", "bootstrap")
id <- paste(r$law, r$d)
a <- r[!duplicated(id), 1:3]
a[4:7] <- lapply(r[4:7], function(v) round(tapply(v, factor(id, unique(id)), mean), 4))
options(width = 160)
cat(sprintf("Share of samples that miss the effect d, n = %d, %d samples, %d resamples, level 95%% [%.0f s]\n", n, R, B, proc.time()[[3L]] - t0))
print(a, row.names = FALSE)
cat("Monte Carlo standard error at 0.05:", signif(sqrt(.05 * .95 / R), 2), "\n\n")

t0 <- proc.time()[[3L]]
N <- 200                                                   # sample size of the screen
w <- c(readRDS("cache/search-200-own.rds"), readRDS("cache/search-1000-own.rds"))
S <- lapply(w, function(z) list(p = z$p, d = z$d[1L], src = "search"))
set.seed(77)
for (i in 1:4000) { g <- uc_sample_true(1L, alpha_shape = sample(c(.1, .2, .5), 1L)); S <- c(S, list(list(p = g$p, d = g$ate, src = "random"))) }
screen <- function(z, R, B, seed) {
  set.seed(seed); s0 <- matrix(near_par(z$p, z$d), 24L)
  mean(apply(rmultinom(R, N, z$p), 2L, function(x) rej(x, z$d, s0, subs = NULL, B = B)[[2L]]))
}
v <- unlist(mc(S, screen, R = 200, B = 99, seed = 1))
top <- order(-v)[1:30]
v2 <- unlist(mc(S[top], screen, R = 4000, B = 199, seed = 2))
cat(sprintf("Bootstrap, n = %d: %d laws screened with 200 samples; the 30 worst again with 4000 new samples [%.0f s]\n", N, length(S), proc.time()[[3L]] - t0))
o <- order(-v2)[1:10]
for (i in o) cat(sprintf("  misses %.4f (se %.4f), %s, d = %.4f, n p = %s\n", v2[i], sqrt(v2[i] * (1 - v2[i]) / 4000), S[[top[i]]]$src, S[[top[i]]]$d,
                         paste(formatC(N * S[[top[i]]]$p, digits = 3, format = "g"), collapse = " ")))
