# Large samples, law held fixed: an upper bound on the limit of T(d0) at a law with parameters (alpha, beta, px0) and own
# effect d0 = beta[3] - beta[2]. Moving the parameters by v / sqrt(n) inside the parameter set, with the effect fixed and
# no mass on cells that p0 leaves empty, moves p by J v / sqrt(n). So limsup T(d0) <= min over such v of |G - J v|^2 in
# the metric of p0, with G the Gaussian limit of sqrt(n) (phat - p0). The v form a cone, so this is a distance to a cone.
# The script draws parameters from every kind of support pattern and looks for the largest 95% quantile of that bound.
# It says nothing about laws whose rare cells have expected counts of order 1; search.R and exact-limit.R cover those.
source("common.R")
b0 <- c(0, 1, 0, 1); b1 <- c(0, 0, 1, 1)
c0 <- outer(1:4, 1:4, function(i, j) 1 + 2 * b0[j] + 4 * b0[i])
c1 <- outer(1:4, 1:4, function(i, j) 2 + 2 * b1[j] + 4 * b1[i])
unit <- diag(8)

cone <- function(al, be, q) {
  p <- law_of(al, be, q); K <- p > 0
  I <- al > 0; J <- be > 0
  gen <- NULL; con <- NULL                                  # generators in cell space; rows: d alpha, d beta, d effect
  add <- function(g, r) { gen <<- cbind(gen, g); con <<- cbind(con, r) }
  up <- function(cells0, cells1, w, r) {                     # more mass on one type, split over X in any way inside K
    ch <- lapply(which(w > 0), function(k) c(cells0[k], cells1[k])[K[c(cells0[k], cells1[k])]])
    if (any(lengths(ch) == 0)) return()
    for (z in split(as.matrix(expand.grid(ch)), seq_len(prod(lengths(ch))))) add(unit[, z, drop = FALSE] %*% w[w > 0], r)
  }
  for (i in 1:4) {
    up(c0[i, ], c1[i, ], be, c(1, 0, 0))
    if (I[i]) add(-(unit[, c0[i, ]] %*% (be * q[i, ]) + unit[, c1[i, ]] %*% (be * (1 - q[i, ]))), c(-1, 0, 0))
  }
  for (j in 1:4) {
    e <- (j == 3) - (j == 2)
    up(c0[, j], c1[, j], al, c(0, 1, e))
    if (J[j]) add(-(unit[, c0[, j]] %*% (al * q[, j]) + unit[, c1[, j]] %*% (al * (1 - q[, j]))), c(0, -1, -e))
  }
  for (i in which(I)) for (j in which(J)) if (K[c0[i, j]] && K[c1[i, j]]) {
    g <- unit[, c0[i, j]] - unit[, c1[i, j]]
    if (q[i, j] < 1) add(g, c(0, 0, 0))
    if (q[i, j] > 0) add(-g, c(0, 0, 0))
  }
  list(p = p, K = K, A = rbind(gen[K, , drop = FALSE] / sqrt(p[K]), 1e4 * con))
}
Tlim <- function(z, R) {
  k <- sum(z$K); if (k < 2) return(numeric(R))
  s <- sqrt(z$p[z$K]); G <- matrix(rnorm(k * R), k); G <- G - s %*% crossprod(s, G)
  apply(G, 2L, function(g) nnls::nnls(z$A, c(g, 0, 0, 0))$deviance)
}
draw <- function() {
  s <- function() { v <- numeric(4); k <- sample(4, sample(4, 1)); v[k] <- rgamma(length(k), sample(c(.5, 1, 5), 1)) + .02; v / sum(v) }
  f <- sample(c(0, 0.2, 0.6), 1)                             # share of px0 strictly between 0 and 1
  q <- ifelse(runif(16) < f, runif(16, .05, .95), sample(0:1, 16, TRUE))
  list(al = s(), be = s(), q = matrix(q, 4))
}
q95 <- function(t) sort(t)[ceiling(.95 * length(t))]

# Check: the bound against T(d0) itself at n = 1e6. The bound may be larger, because the same p and effect can have
# other parameters.
set.seed(5)
chk <- replicate(200, draw(), simplify = FALSE)
one <- function(i, ...) {
  set.seed(i); l <- chk[[i]]; z <- cone(l$al, l$be, l$q)
  t <- em_T(rmultinom(400, 1e6, z$p), l$be[3] - l$be[2], cbind(par_of(l$al, l$be, l$q)), ...)
  b <- Tlim(z, 4000)
  c(mean(t), mean(b), mean(t) > mean(b) + 3.5 * (sd(t) / 20 + sd(b) / 63) + 0.02)
}
r <- do.call(rbind, mc(seq_along(chk), one, nr = 2L, maxit = 3000L))
cat("200 random laws, n = 1e6: mean of T(d0) within 0.1 of the mean of the bound:", sum(abs(r[, 1] - r[, 2]) < 0.1),
    "; clearly above it:", sum(r[, 3]), "\n")
bad <- which(r[, 3] == 1)                                   # EM converges slowly at n = 1e6: longer runs for these
if (length(bad)) {
  r2 <- do.call(rbind, mc(bad, one, nr = 10L, maxit = 100000L, tol = 1e-9))
  cat("  the same laws with longer EM runs: T(d0)", paste(round(r2[, 1], 3), collapse = " "), "; bound", paste(round(r2[, 2], 3), collapse = " "),
      "; still clearly above:", sum(r2[, 3]), "\n")
}

N <- 60000; t0 <- proc.time()[[3L]]
set.seed(6); S <- replicate(N, draw(), simplify = FALSE)
v <- unlist(mc(split(seq_len(N), rep(1:150, length.out = N)), function(I) { set.seed(I[1]); sapply(I, function(i) q95(Tlim(do.call(cone, unname(S[[i]])), 200))) }))
v[unlist(split(seq_len(N), rep(1:150, length.out = N)))] <- v
top <- order(-v)[1:300]
w <- unlist(mc(top, function(i) { set.seed(1); q95(Tlim(do.call(cone, unname(S[[i]])), 20000)) }))
cat(sprintf("%d random support patterns [%.0f s]; 95%% quantile of the bound, quantiles over laws (200 draws):\n", N, proc.time()[[3L]] - t0))
print(round(quantile(v, c(.5, .9, .99, 1)), 2))
cat("300 largest again with 20,000 draws: largest", paste(round(sort(w, decreasing = TRUE)[1:8], 3), collapse = " "), "; chi-square with 2 df:", round(qchisq(.95, 2), 3), "\n")
for (i in top[order(-w)][1:4]) { l <- S[[i]]; cat(sprintf("  d0 = %.3f, p = %s\n", l$be[3] - l$be[2], paste(formatC(law_of(l$al, l$be, l$q), digits = 2, format = "g"), collapse = " "))) }
saveRDS(list(laws = S[top], q95 = w), "cache/cone.rds")
