# Adversarial search for UC laws at which the likelihood set with a small cut-off misses the true effect (what = own)
# or some effect of the identified set (what = set).
#
# A law is given by its shares (alpha, beta) and px0[i, j] = P(X = 0 | types). Its own effect d0 is a member of its
# identified set, and every member is the own effect of some such choice. So the search over the 22 free parameters
# covers all pairs (law, compatible effect).
# For "set" the statistic is the largest T(d) over d0, the two ends of the piece of the identified set that contains d0
# (found by bisection with EM, to about 1e-3) and two points in between. That is a lower bound on the largest T(d) over
# the whole set, up to the EM error.
# Objectives: "miss", the share of samples with statistic > 2.71, and "q95", its 95% quantile.
# 1. Many random sparse laws; 2. hill climbing from the best, with fixed random numbers; 3. fresh samples for the winners,
# with more EM starts. search-check.R then runs the package solver on samples of the winners.
# T comes from EM, which gives an upper bound, so the shares here are upper estimates until then.
#
# Usage: Rscript search.R n own|set laws chains steps
source("common.R")
arg <- commandArgs(TRUE)
n <- as.numeric(arg[1L]); what <- arg[2L]
nlaws <- as.numeric(arg[3L]); chains <- as.numeric(arg[4L]); steps <- as.numeric(arg[5L])

share <- function(u) { v <- exp(u - max(u)); v[v < 1e-7] <- 0; v / sum(v) }
decode <- function(u) list(al = share(u[1:4]), be = share(u[5:8]), px0 = matrix(plogis(u[9:24]), 4L))
draw <- function() {
  s <- function() {
    v <- log(rgamma(4, sample(c(0.15, 0.4, 1), 1L)) + 1e-12)
    rare <- runif(4) < 0.3                                  # shares of order 1 / n
    if (any(rare) && !all(rare)) v[rare] <- max(v[!rare]) + log(runif(sum(rare), 0.3, 8) / n)
    v
  }
  u <- if (runif(1) < 0.5) sample(c(-20, 20), 16L, TRUE) else ifelse(runif(16) < 0.6, sample(c(-20, 20), 16L, TRUE), rnorm(16, 0, 2))
  near <- runif(16) < 0.2 & abs(u) == 20
  u[near] <- sign(u[near]) * log(n / runif(sum(near), 0.3, 8))
  if (runif(1) < 0.3) u <- rep(u[1:4], each = 4L)           # X depends on the Y type only
  c(s(), s(), u)
}
# The law itself, and two mixtures with an interior law with the same effect.
starts_of <- function(l) {
  d <- l$be[3L] - l$be[2L]
  b <- c(1, 1, 1, 1) * (1 - abs(d)) / 4; b[if (d >= 0) 3L else 2L] <- (1 - abs(d)) / 4 + abs(d)
  mix <- function(w) par_of((1 - w) * l$al + w / 4, (1 - w) * l$be + w * b, (1 - w) * l$px0 + w / 2)
  cbind(par_of(l$al, l$be, l$px0), mix(0.02), mix(0.2))
}
# Parameters of laws equal to p (up to about 1e-4) with the effects described above.
halvings <- 10                                              # 1e-3 is coarse when n = 1000; search-candidate.R uses 20
members <- function(p, l) {
  big <- 1e6 * p; d0 <- l$be[3L] - l$be[2L]; s0 <- starts_of(l)
  fit <- function(d, s) em_T(big, d, s, nr = 2L, maxit = 2000L, tol = 1e-4, stop = 0.02, par = TRUE)
  end <- function(to) {
    a <- d0; best <- l
    for (k in seq_len(halvings)) {
      m <- (a + to) / 2; f <- fit(m, starts_of(best))
      if (f$T <= 0.02) { a <- m; best <- split_par(f$par[, 1L]) } else to <- m
    }
    best
  }
  e <- list(end(max(-1, sum(p[c(1, 4, 5, 8)]) - 1)), end(sum(p[c(1, 4, 5, 8)])))
  eff <- function(z) z$be[3L] - z$be[2L]
  out <- c(list(l), e)
  for (d in eff(e[[1L]]) + (1:2) / 3 * (eff(e[[2L]]) - eff(e[[1L]]))) {
    f <- fit(d, s0); if (f$T <= 0.02) out <- c(out, list(split_par(f$par[, 1L])))
  }
  out
}
T_of <- function(u, R, seed, nr = 3L, stop = 2.70, maxit = 1000L, m = NULL) {
  l <- decode(u); p <- law_of(l$al, l$be, l$px0)
  set.seed(seed)
  if (is.null(m)) m <- if (what == "own") list(l) else members(p, l)
  x <- rmultinom(R, n, p)
  key <- apply(x, 2L, paste, collapse = " "); k <- !duplicated(key)   # each distinct table once
  t <- vapply(m, function(z) em_T(x[, k, drop = FALSE], z$be[3L] - z$be[2L], starts_of(z), nr = nr, maxit = maxit, tol = 1e-5, stop = stop),
              numeric(sum(k)))
  apply(matrix(t, sum(k)), 1L, max)[match(key, key[k])]
}
score <- function(t, objective) if (objective == "miss") mean(t > 2.71) else sort(t)[ceiling(0.95 * length(t))]

t0 <- proc.time()[[3L]]
set.seed(100 + n)
pool <- replicate(nlaws, draw(), simplify = FALSE)
s <- mc(split(seq_along(pool), rep(1:(8 * cores), length.out = length(pool))), function(I) {
  sapply(I, function(i) { t <- T_of(pool[[i]], 300, i); c(i, score(t, "miss"), score(t, "q95")) })
})
s <- do.call(cbind, s); s <- s[, order(s[1L, ])]
cat(sprintf("n = %d, %s. Step 1: %d random laws, 300 samples each [%.0f s]\n", n, what, nlaws, proc.time()[[3L]] - t0))
cat("  share of samples above 2.71: quantiles over laws\n"); print(round(quantile(s[2L, ], c(.5, .75, .9, .99, .999, 1)), 3))
cat("  95% quantile (about 2.7 or less is not resolved): quantiles over laws\n"); print(round(quantile(s[3L, ], c(.5, .75, .9, .99, .999, 1)), 2))

climb <- function(job) {
  set.seed(job$seed)
  R <- 1000; sd <- 0.7
  u <- pool[[job$from]]; v <- score(T_of(u, R, job$seed), job$objective)
  for (it in seq_len(steps)) {
    w <- u; k <- runif(24) < sample(c(0.05, 0.15, 0.4), 1L); if (!any(k)) k[sample(24, 1L)] <- TRUE
    w[k] <- if (runif(1) < 0.15) sample(c(-20, 0, 20), sum(k), TRUE) else w[k] + rnorm(sum(k), 0, sd)
    w[9:24] <- pmin(pmax(w[9:24], -20), 20); w[1:4] <- w[1:4] - max(w[1:4]); w[5:8] <- w[5:8] - max(w[5:8])
    r <- .Random.seed
    v1 <- score(T_of(w, R, job$seed), job$objective)
    assign(".Random.seed", r, envir = .GlobalEnv)
    if (v1 >= v) { if (v1 > v) sd <- min(sd * 1.3, 3); u <- w; v <- v1 } else sd <- max(sd * 0.98, 0.03)
  }
  list(u = u, v = v, objective = job$objective)
}
jobs <- list()
for (o in c("miss", "q95")) {
  top <- order(-s[if (o == "miss") 2L else 3L, ])[seq_len(min(500, nlaws))]
  set.seed(7)
  from <- c(top[seq_len(ceiling(chains / 3))], sample(top, chains - ceiling(chains / 3)))
  jobs <- c(jobs, lapply(seq_along(from), function(i) list(from = from[i], objective = o, seed = 1000L * (o == "q95") + i)))
}
w <- mc(jobs, climb)
cat(sprintf("Step 2: %d chains of %d steps for each objective, 1000 samples [%.0f s]\n", chains, steps, proc.time()[[3L]] - t0))
for (o in c("miss", "q95")) cat("  best values,", o, ":", round(sort(sapply(w[sapply(w, `[[`, "objective") == o], `[[`, "v"), decreasing = TRUE)[1:12], 3), "\n")

cuts <- c(2.71, 3.84, 5.99, 7.3, 9, 11)
fresh <- mc(w, function(z) {
  l <- decode(z$u); p <- law_of(l$al, l$be, l$px0)
  m <- if (what == "own") list(l) else members(p, l)
  t <- T_of(z$u, 10000, 999999L, nr = 10L, stop = 0, maxit = 3000L, m = m)
  list(objective = z$objective, n = n, what = what, p = p, d = sapply(m, function(a) a$be[3L] - a$be[2L]), l = l,
       miss = sapply(cuts, function(cc) mean(t > cc)), q95 = score(t, "q95"))
})
cat(sprintf("Step 3: fresh samples, 10000 per law, 13 EM starts [%.0f s]\n", proc.time()[[3L]] - t0))
for (o in c("miss", "q95")) {
  z <- fresh[sapply(fresh, `[[`, "objective") == o]
  z <- z[order(-sapply(z, function(a) if (o == "miss") a$miss[1L] else a$q95))][1:6]
  cat("  best six for", o, "; miss at", cuts, "; expected counts n p in the order p000, p100, p010, p110, p001, p101, p011, p111\n")
  for (a in z) cat(sprintf("    %s; q95 %.2f; effects %s; n p = %s\n", paste(sprintf("%.3f", a$miss), collapse = " "), a$q95,
                           paste(sprintf("%.4f", a$d), collapse = " "), paste(formatC(n * a$p, digits = 3, format = "g"), collapse = " ")))
}
dir.create("cache", showWarnings = FALSE)
saveRDS(fresh, sprintf("cache/search-%d-%s.rds", n, what))
