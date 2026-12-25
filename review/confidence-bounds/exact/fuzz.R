# Proofs for random data, written as text for check.py, and a local search for counterexamples.
# Rscript fuzz.R <directory for the proofs>
suppressMessages(pkgload::load_all("../../../r-pkg", quiet = TRUE))
dir <- commandArgs(TRUE)[1]; dir.create(dir, FALSE, TRUE)
two <- c(.01, .01, .44, .04, .04, .44, .01, .01)

write_proof <- function(p, file) {
  s <- function(v) paste(as.character(gmp::as.bigq(v)), collapse = " ")
  r <- p$region
  out <- c(paste("method", r$method), paste("model", p$model), paste("branch", p$branch), paste("counts", s(r$counts)),
           paste("cutoff", s(r$cutoff)), paste("range", s(p$ate_range)))
  if (r$method == "box") out <- c(out, paste("lower", s(r$lower)), paste("upper", s(r$upper)))
  for (i in seq_along(p$rows$cell)) {
    out <- c(out, paste("row", p$rows$cell[i], if (is.na(p$rows$at[i])) "NA" else s(p$rows$at[i]), s(p$rows$intercept[i]), s(p$rows$slope[i])))
  }
  for (z in p$tree) out <- c(out, switch(z$type, empty = "empty", split = paste("split", z$coordinate, s(z$at), s(z$children)),
                                         dual = paste("dual", length(z$row), if (length(z$row)) paste(s(z$row), s(z$weight)), s(c(z$lower, z$upper, z$ate)))))
  writeLines(out, file)
}

# Smallest residual found for a law of the model with its effect in a range: BFGS from random starts
# over log shares and logit splits, with a penalty for the range. An upper bound on the true minimum.
inc <- outer(1:8, .uc_mass_index()$cell, `==`) + 0
law <- function(th, iv) {
  sm <- function(v) { v <- exp(v - max(v)); v / sum(v) }
  a <- if (iv) { v <- sm(th[1:2]); c(v[1], 0, 0, v[2]) } else sm(th[1:4])
  b <- sm(th[5:8])
  M <- c(outer(a, b)); w0 <- M * plogis(th[9:24])
  list(p = c(inc %*% c(w0, M - w0)), ate = b[3] - b[2])
}
attack <- function(proof, reg, starts = 3) {
  rg <- as.numeric(proof$ate_range); n <- reg$n
  if (proof$model == "none") return(Inf)
  res <- function(p) if (reg$method == "box") n * sum(pmax(0, p - reg$g[1:8], -reg$g[9:16] - p)) else .uc_lr_stat(reg$counts, pmax(p, 1e-300))
  best <- Inf
  for (s in seq_len(starts)) {
    th <- rnorm(24, 0, 2)
    for (pen in c(1e2, 1e4, 1e6)) {
      f <- function(th) { l <- law(th, proof$model == "iv"); min(res(l$p), 1e12) + pen * max(0, rg[1] - l$ate, l$ate - rg[2]) }
      th <- optim(th, f, method = "BFGS", control = list(maxit = 200))$par
    }
    l <- law(th, proof$model == "iv")
    if (l$ate >= rg[1] - 1e-9 && l$ate <= rg[2] + 1e-9) best <- min(best, res(l$p))
  }
  best
}

draw <- function(k) {
  set.seed(20261225 + k)
  n <- sample(c(20, 100, 1000, 10000, 1e6), 1)
  p <- switch(k %% 4 + 1, { v <- rgamma(8, .5); v / sum(v) }, uc_sample_true(1, alpha_shape = .5, seed = k)$p,
              { v <- two + runif(8, 0, .005); v / sum(v) }, { v <- rgamma(8, .1) + 1e-12; v / sum(v) })
  as.numeric(rmultinom(1, n, p))
}
tot <- c(sets = 0, proofs = 0, invalid = 0, incomplete = 0, rejected = 0, gaps = 0, not_contained = 0, broken = 0, status_differs = 0)
slack <- numeric(0); times <- numeric(0)
for (k in 1:80) {
  x <- draw(k)
  m <- sample(c("uc", "uc", "uc", "iv", "none"), 1); g <- sample(c("lr", "lr", "lr_chisq", "lr_finite", "box"), 1)
  t <- system.time(b <- suppressMessages(uc_ate_confint(x, model = m, region = g, exact = TRUE, grid_n = if (k %% 8 == 2) 9 else 0,
                                                        max_nodes = 1500, time_limit = 40)))[[3]]
  e <- b$exact; times <- c(times, t)
  tot["sets"] <- tot["sets"] + 1; tot["incomplete"] <- tot["incomplete"] + !e$complete; tot["rejected"] <- tot["rejected"] + e$rejected
  tot["gaps"] <- tot["gaps"] + nrow(e$gaps); tot["status_differs"] <- tot["status_differs"] + (e$rejected != (b$status == "model_rejected"))
  if (!e$rejected && !anyNA(b$interval)) {
    tot["not_contained"] <- tot["not_contained"] + !(e$interval[1] <= b$interval[1] && b$interval[2] <= e$interval[2])
  }
  if (!e$complete || e$rejected) cat("set", k, "counts", x, m, g, b$status, "float", b$interval, "float complete", b$complete, "proved", e$interval, "rejected", e$rejected, "complete", e$complete, round(t, 1), "s\n")
  for (i in seq_along(e$proofs)) {
    v <- uc_check_proof(e$proofs[[i]])
    tot["proofs"] <- tot["proofs"] + 1; tot["invalid"] <- tot["invalid"] + !v$valid
    write_proof(e$proofs[[i]], file.path(dir, sprintf("%03d-%d.txt", k, i)))
    a <- attack(e$proofs[[i]], b$region)
    lb <- as.numeric(v$residual_lb)
    if (is.finite(a)) slack <- c(slack, a - lb)
    if (a < lb - 1e-7) { tot["broken"] <- tot["broken"] + 1; cat("BROKEN", k, i, a, lb, "\n") }
  }
}
print(tot)
cat("time per set: median", round(median(times), 1), "s, max", round(max(times), 1), "s\n")
cat("smallest residual found minus proved bound:", length(slack), "attacks; quantiles", signif(quantile(slack), 3), "\n")

# Ranges inside a gap: the acceptance case, and two whole gaps as reported in acceptance.out.
inside <- function(lab, x, range, file) {
  r <- uc_confidence_region(round(x))
  e <- .uc_region_exclude(r, range)
  write_proof(e$proof, file.path(dir, file))
  cat(lab, "proved >=", as.numeric(uc_check_proof(e$proof)$residual_lb), "; smallest found", attack(e$proof, r, 40), "\n")
}
set.seed(1)
inside("two intervals 5000, [-0.6, -0.4]:", 5000 * two, gmp::as.bigq(c("-3/5", "-2/5")), "acceptance.txt")
inside("two intervals 5000, [-0.7071, -0.3553]:", 5000 * two, c(-.7071, -.3553), "gap1.txt")
inside("not in UC 12000, [-0.7873, -0.0029]:", 12000 * c(0, 0, .40, .05, .05, .50, 0, 0), c(-.7873, -.0029), "gap2.txt")
