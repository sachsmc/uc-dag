# PILOT of the width study: the run behind width-pilot.rds and the numbers in the talk
# (25 December 2026; 12 workers; package source at 4b823d0). Kept as it was run, except for this
# header. It stops searches at 60 s per side, so a rerun can differ slightly in the laws that did
# not finish. It writes explore_width.rds to TMPDIR. width-study.R is the planned replacement:
# larger, with an IV scenario and a gap search, and reproducible (node limits only). Not yet run.
suppressMessages(pkgload::load_all("/home/micsac/Methods/uc-dag-hermes/r-pkg", quiet = TRUE))
library(parallel)
types <- list(c(0L,0L), c(1L,0L), c(0L,1L), c(1L,1L))
make_p <- function(al, be, px) {           # px[rz, ry] = P(X = 0 | types)
  p <- numeric(8)
  for (i in 1:4) for (j in 1:4) {
    m <- al[i] * be[j]
    a <- uc_idx(0L, types[[j]][1], types[[i]][1]); b <- uc_idx(1L, types[[j]][2], types[[i]][2])
    p[a] <- p[a] + m * px[i, j]; p[b] <- p[b] + m * (1 - px[i, j])
  }
  p / sum(p)
}
rd <- function(k, a) { x <- rgamma(k, a); x / sum(x) }
set.seed(20261225)
N <- 150
cfg <- expand.grid(shape = c(0.2, 0.5, 1), kernel = c("uniform", "determ", "logit"), stringsAsFactors = FALSE)
jobs <- list()
for (r in seq_len(nrow(cfg))) for (k in 1:N) {
  al <- rd(4, cfg$shape[r]); be <- rd(4, cfg$shape[r])
  px <- switch(cfg$kernel[r],
    uniform = matrix(runif(16), 4, 4),
    determ = matrix(rbinom(16, 1, .5), 4, 4),
    logit = plogis(outer(rnorm(4, 0, 2), rnorm(4, 0, 2), "+")))
  jobs[[length(jobs) + 1]] <- list(cfg = r, p = make_p(al, be, px), ate = be[3] - be[2])
}
for (k in 1:N) jobs[[length(jobs) + 1]] <- list(cfg = 0, p = rd(8, 1), ate = NA)
one <- function(j) {
  p <- j$p
  m <- uc_manski_ate_bounds(p); e <- uc_evans_ate_bounds(p); b <- uc_balke_pearl_bounds(p)
  lo <- try(uc_ate_bracket(p, "lower", gap_tol = 1e-3, max_nodes = 4000L, time_limit = 60), silent = TRUE)
  up <- try(uc_ate_bracket(p, "upper", gap_tol = 1e-3, max_nodes = 4000L, time_limit = 60), silent = TRUE)
  g <- function(x, f) if (inherits(x, "try-error")) NA else x[[f]]
  data.frame(cfg = j$cfg, ate = j$ate, man_lo = m$ate_lo, man_hi = m$ate_hi, ev_lo = e$ate_lo, ev_hi = e$ate_hi,
             bp_lo = b$ate_lo, bp_hi = b$ate_hi, lo_in = g(lo, "inner"), hi_in = g(up, "inner"),
             lo_out = g(lo, "outer"), hi_out = g(up, "outer"), done = isTRUE(g(lo, "complete")) && isTRUE(g(up, "complete")),
             t(setNames(p, paste0("p", c("000","100","010","110","001","101","011","111")))))
}
d <- do.call(rbind, mclapply(jobs, one, mc.cores = 12, mc.preschedule = FALSE))
saveRDS(list(d = d, cfg = cfg), file.path(Sys.getenv("TMPDIR"), "explore_width.rds"))
d$w <- d$hi_out - d$lo_out; d$wi <- d$hi_in - d$lo_in; d$we <- d$ev_hi - d$ev_lo
for (r in 0:nrow(cfg)) {
  x <- d[d$cfg == r, ]
  cat(sprintf("%-22s n=%d done=%.2f  UC width q05/25/50/75/95: %s | min %.3f | <0.99: %.2f <0.9: %.2f <0.75: %.2f | Evans med %.3f <0.99: %.2f | IV-ok %.2f\n",
    if (r) paste(cfg$shape[r], cfg$kernel[r]) else "Dirichlet(1) on p", nrow(x), mean(x$done),
    paste(sprintf("%.3f", quantile(x$w, c(.05,.25,.5,.75,.95), na.rm = TRUE)), collapse = " "), min(x$w, na.rm = TRUE),
    mean(x$w < .99, na.rm = TRUE), mean(x$w < .9, na.rm = TRUE), mean(x$w < .75, na.rm = TRUE), median(x$we, na.rm = TRUE), mean(x$we < .99, na.rm = TRUE), mean(!is.na(x$bp_lo))))
}
cat("coverage violations:", sum(d$ate < d$lo_out - 1e-9 | d$ate > d$hi_out + 1e-9, na.rm = TRUE), "\n")
print(head(d[order(d$w), c("cfg","w","wi","we","lo_out","hi_out","ate", grep("^p[01]", names(d), value = TRUE))], 12), digits = 3)
