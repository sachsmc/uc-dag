# ==============================================================================
# lr_cutoffs.R — cut-offs for the likelihood-ratio confidence region of eight cells
#
# For X ~ multinomial(n, p) with eight cells let LR(p) = 2 n KL(X/n || p). This script looks
# for the smallest cut-off c(n, level) with
#   max over p of P(LR(p) > c) <= 1 - level,
# for level 0.90, 0.95, 0.99 and a grid of n. uc_confidence_region(method = "lr") uses the
# result, inst/extdata/uc_lr_cutoffs.csv.
#
# For one p the tail comes from a dynamic programme over the counts (lr_tail.cpp) and is exact
# up to a grid of step H for the statistic and floating-point error. The maximum over p comes
# from a SEARCH, not from a proof: a larger tail at a law the search did not visit is possible.
#
#   1. Families: r cells with common expected count lambda, the other 8 - r equal.
#   2. Local search (Nelder-Mead on log p) for the law with the largest critical value, from
#      the best family laws and from random laws (step 0.02, rounded to nearest).
#   3. The best laws again with step 0.002, rounded up: `found` is the largest critical value.
#   4. `cutoff` = found + MARGIN, rounded up to one decimal. The margin covers laws the search
#      missed and values of n between grid points.
#   5. A new local search, from other random starts, for the largest tail at `cutoff`. The best
#      laws of both searches are evaluated with step 0.002, rounded up: `worst_tail`, at the
#      expected counts `worst_law`. If it is above 1 - level, `cutoff` goes up by 0.1 and step 5
#      is repeated.
# Laws with several large cells are slow to evaluate, and their tails are smaller. So for n > 1000
# the random starts have six or seven rare cells, and laws with fewer rare cells enter only
# through the families; for n >= 10000 all starts have seven rare cells and the families six or
# seven. The column `seconds` is the time of the job.
#
# Usage (from r-pkg/, needs Rcpp and a C++ compiler):
#   Rscript inst/scripts/lr_cutoffs.R
# The stored table took about 45 minutes with 15 workers.
# UC_BENCH_JOBS sets the number of worker processes (Unix), UC_LR_NS an R expression for the
# grid of n, and UC_LR_OUT the output file.
# ==============================================================================

Rcpp::sourceCpp("inst/scripts/lr_tail.cpp")
jobs <- as.integer(Sys.getenv("UC_BENCH_JOBS", "1"))
LEVELS <- c(0.90, 0.95, 0.99)
NS <- c(10:60, seq(65, 100, 5), 110, 120, 135, 150, 175, 200, 250, 300, 400, 500, 700, 1000, 1500, 2000,
        3000, 5000, 7000, 10000, 20000, 30000, 50000, 100000)
if (nzchar(Sys.getenv("UC_LR_NS"))) NS <- eval(parse(text = Sys.getenv("UC_LR_NS")))
MARGIN <- 0.1
CMAX <- 23

softmax <- function(z) { p <- exp(z - max(z)); p / sum(p) }
tail_at <- function(p, n, c, H, mode) 1 - lr_cdf(p, n, c, H, mode)[floor(c / H + 1e-9) + 1]
# Critical value at p: the first grid point with tail <= 1 - level (smooth = FALSE), or a value
# interpolated within the last step, which gives the local search a slope.
crit_at <- function(p, n, level, H, mode, smooth = FALSE) {
  tl <- 1 - lr_cdf(p, n, CMAX, H, mode)
  j <- which(tl <= 1 - level + 1e-12)[1]
  if (is.na(j)) stop("CMAX is too small")
  if (!smooth || j == 1) return((j - 1) * H)
  (j - 1) * H - H * (1 - level - tl[j]) / (tl[j - 1] - tl[j])
}
family <- function(n) {
  out <- if (n < 1e4) list(rep(1 / 8, 8))
  for (r in if (n >= 1e4) 6:7 else 1:7) {
    top <- min(9, 0.98 * n / r)
    for (l in exp(seq(log(min(0.05, top / 20)), log(top), length.out = if (n > 1000 && r < 6) 12 else 40)))
      out[[length(out) + 1]] <- c(rep(l / n, r), rep((1 - r * l / n) / (8 - r), 8 - r))
  }
  out
}
random_law <- function(n) {
  if (n <= 1000) {
    p <- stats::rgamma(8, sample(c(0.2, 0.5, 1, 3), 1)) + 1e-12
    p <- p / sum(p) + stats::runif(1, 0, 1) / n
  } else {
    r <- if (n >= 1e4) 7 else sample(6:7, 1)
    p <- c(stats::rgamma(r, 3, 1) / n, rep(1, 8 - r))
    p[(r + 1):8] <- (1 - sum(p[1:r])) / (8 - r)
  }
  p / sum(p)
}
local <- function(f, starts) lapply(starts, function(p) {
  o <- stats::optim(log(p), function(z) f(softmax(z)), control = list(fnscale = -1, maxit = 400, reltol = 1e-7))
  list(p = softmax(o$par), value = o$value)
})
top <- function(ps, v, k) ps[order(-v)[seq_len(min(k, length(ps)))]]
top_laws <- function(s, k) top(lapply(s, `[[`, "p"), vapply(s, `[[`, 0, "value"), k)

one <- function(job) {
  n <- job$n; level <- job$level; t0 <- proc.time()[["elapsed"]]
  set.seed(1000 * match(level, LEVELS) + n)
  randoms <- function() replicate(10, random_law(n), simplify = FALSE)
  fam <- family(n)
  best <- top(fam, vapply(fam, crit_at, 0, n = n, level = level, H = 0.04, mode = 0L, smooth = TRUE), 6)
  s <- local(function(p) crit_at(p, n, level, 0.02, 0L, TRUE), c(best, randoms()))
  laws <- c(top_laws(s, 8), best)
  fine <- vapply(laws, crit_at, 0, n = n, level = level, H = 0.002, mode = 1L)
  found <- max(fine)
  cutoff <- ceiling((found + MARGIN) * 10 - 1e-6) / 10
  near <- function(p) softmax(log(p) + stats::rnorm(8, 0, 0.15))
  repeat {
    s <- local(function(p) tail_at(p, n, cutoff, 0.02, 0L),
               c(laws[order(-fine)[1:3]], lapply(best[1:3], near), randoms()))
    cand <- c(laws, top_laws(s, 8))
    tails <- vapply(cand, tail_at, 0, n = n, c = cutoff, H = 0.002, mode = 1L)
    if (max(tails) <= 1 - level) break
    cutoff <- cutoff + 0.1
  }
  w <- which.max(tails); secs <- proc.time()[["elapsed"]] - t0
  cat(sprintf("n %6d level %.2f found %.3f cutoff %.1f worst %.5f  %5.0f s\n", n, level, found, cutoff, tails[w], secs))
  data.frame(n = n, level = level, found = found, cutoff = cutoff, worst_tail = signif(tails[w], 4),
             worst_law = paste(trimws(formatC(sort(n * cand[[w]]), digits = 3, format = "fg")), collapse = " "),
             seconds = round(secs))
}

todo <- list()
for (n in rev(NS)) for (level in LEVELS) todo[[length(todo) + 1]] <- list(n = n, level = level)
res <- if (jobs > 1) parallel::mclapply(todo, one, mc.cores = jobs, mc.preschedule = FALSE) else lapply(todo, one)
bad <- !vapply(res, is.data.frame, NA)
if (any(bad)) stop(sum(bad), " jobs failed; first: ", format(res[[which(bad)[1]]]))
tab <- do.call(rbind, res)
tab <- tab[order(tab$level, tab$n), ]
stopifnot(tab$worst_tail <= 1 - tab$level + 1e-12)
utils::write.csv(tab, Sys.getenv("UC_LR_OUT", "inst/extdata/uc_lr_cutoffs.csv"), row.names = FALSE)
