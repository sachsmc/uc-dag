# Adversarial search against a candidate cut-off: is there a UC law at which the likelihood set with this cut-off misses
# the true effect (own) or part of the identified set (set) in more than 5% of samples?
# Starts: random laws as in search.R; the winners of search.R; the worst support patterns of cone.R, as they are and
# with some types made rare; family 2 of exact.R near its worst case. Then hill climbing on the share of samples above
# the cut-off, with fixed random numbers, and fresh samples for the winners. T comes from EM (an upper bound).
#
# Usage: Rscript search-candidate.R n own|set laws chains steps cut-off
code <- readLines("search.R")
eval(parse(text = code[seq_len(grep("^t0 <- proc.time", code)[1L] - 1L)]))    # the functions of search.R
crit <- as.numeric(arg[6L])
halvings <- 20
above_share <- function(u, R, seed) mean(T_of(u, R, seed, nr = 3L, stop = crit) > crit)

encode <- function(al, be, q) {
  s <- function(v) pmax(log(pmax(v, 1e-300) / max(v)), -40)
  c(s(al), s(be), as.numeric(pmin(pmax(qlogis(q), -20), 20)))
}
rare <- function(v) {
  k <- which(v > 0)
  if (length(k) > 1L) { k <- k[-sample(length(k), 1L)]; k <- k[runif(length(k)) < 0.6]; v[k] <- runif(length(k), 1, 12) / n }
  v / sum(v)
}

t0 <- proc.time()[[3L]]
set.seed(200 + n)
pool <- replicate(nlaws, draw(), simplify = FALSE); src <- rep("random", nlaws)
for (f in list.files("cache", "^search-[0-9]+-(own|set).rds$", full.names = TRUE)) {
  z <- lapply(readRDS(f), function(a) encode(a$l$al, a$l$be, a$l$px0)); pool <- c(pool, z); src <- c(src, rep("search.R", length(z)))
}
for (l in readRDS("cache/cone.rds")$laws) {
  pool <- c(pool, list(encode(l$al, l$be, l$q)), replicate(10, encode(rare(l$al), rare(l$be), l$q), simplify = FALSE))
  src <- c(src, rep("cone.R", 11))
}
for (lam in seq(5, 10, by = 0.25)) for (ze in c(.3, .4, .5)) {      # effect -lambda / n, and 1 - lambda / n
  pool <- c(pool, list(encode(c(1 - ze, 0, 0, ze), c(1 - lam / n, lam / n, 0, 0), matrix(1, 4, 4)),
                       encode(c(1 - ze, 0, 0, ze), c(0, 0, 1 - lam / n, lam / n), matrix(1, 4, 4))))
  src <- c(src, rep("family 2", 2))
}
s1 <- unlist(mc(split(seq_along(pool), rep(1:(8 * cores), length.out = length(pool))),
                function(I) setNames(sapply(I, function(i) above_share(pool[[i]], 1000, i)), I)))
s1 <- unname(s1[order(as.integer(sub("^.*\\.", "", names(s1))))])
top <- order(-s1)[1:400]
s2 <- unlist(mc(top, function(i) above_share(pool[[i]], 20000, 1e5 + i)))
cat(sprintf("n = %d, %s, cut-off %.2f. %d starting laws [%.0f s]\n", n, what, crit, length(pool), proc.time()[[3L]] - t0))
cat("  400 best with 20,000 new samples: share above the cut-off, by source (number, largest)\n")
for (k in unique(src)) cat(sprintf("    %s: %d, %.4f\n", k, sum(src[top] == k), if (any(src[top] == k)) max(s2[src[top] == k]) else NA))

climb <- function(job) {
  set.seed(job); u <- pool[[from[job]]]; R <- 4000; v <- above_share(u, R, job); sd <- 0.5
  for (it in seq_len(steps)) {
    w <- u; k <- runif(24) < sample(c(0.05, 0.15, 0.4), 1L); if (!any(k)) k[sample(24, 1L)] <- TRUE
    w[k] <- if (runif(1) < 0.15) sample(c(-20, 0, 20), sum(k), TRUE) else w[k] + rnorm(sum(k), 0, sd)
    w[9:24] <- pmin(pmax(w[9:24], -20), 20); w[1:4] <- w[1:4] - max(w[1:4]); w[5:8] <- w[5:8] - max(w[5:8])
    r <- .Random.seed; v1 <- above_share(w, R, job); assign(".Random.seed", r, envir = .GlobalEnv)
    if (v1 >= v) { if (v1 > v) sd <- min(sd * 1.3, 3); u <- w; v <- v1 } else sd <- max(sd * 0.98, 0.03)
  }
  list(u = u, v = v)
}
o <- top[order(-s2)]
by_src <- split(o, factor(src[o], unique(src[o])))          # chains from every source, the best laws of each first
from <- unlist(lapply(by_src, function(i) i[seq_len(min(length(i), ceiling(chains / length(by_src))))]), use.names = FALSE)
w <- mc(seq_along(from), climb)
cat(sprintf("%d chains of %d steps, 4000 samples: best share %.4f [%.0f s]\n", length(from), steps, max(sapply(w, `[[`, "v")), proc.time()[[3L]] - t0))
fresh <- mc(seq_along(w), function(i) {
  l <- decode(w[[i]]$u); p <- law_of(l$al, l$be, l$px0); m <- if (what == "own") list(l) else members(p, l)
  t <- T_of(w[[i]]$u, 40000, 777777L, nr = 10L, stop = 0, maxit = 3000L, m = m)
  list(p = p, l = l, d = sapply(m, function(a) a$be[3L] - a$be[2L]), miss = mean(t > crit), q95 = score(t, "q95"), from = src[from[i]])
})
v <- sapply(fresh, `[[`, "miss")
cat(sprintf("Fresh samples, 40,000 per law (se %.4f): largest share above the cut-off %.4f; largest 95%% quantile %.2f [%.0f s]\n",
            sqrt(.05 * .95 / 40000), max(v), max(sapply(fresh, `[[`, "q95")), proc.time()[[3L]] - t0))
for (z in fresh[order(-v)][1:6]) cat(sprintf("    %.4f; q95 %.2f; start: %s; effects %s; n p = %s\n", z$miss, z$q95, z$from,
                                             paste(sprintf("%.4f", z$d), collapse = " "), paste(formatC(n * z$p, digits = 3, format = "g"), collapse = " ")))
saveRDS(fresh, sprintf("cache/candidate-%d-%s.rds", n, what))
