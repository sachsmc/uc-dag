# The package solver on samples from the laws found by search.R: is T(d) really above the cut-off?
# For each sample .uc_region_bracket() decides whether d is excluded at the cut-off. "Confirmed" means that the solver
# excluded d (floating point), "contradicted" that it found a law with effect d in the region.
source("common.R")
f <- list.files("cache", "^search-.*rds$", full.names = TRUE)
f <- f[grepl("own", f)]
S <- 150
jobs <- list()
for (g in f) {
  z <- readRDS(g)
  a <- order(-sapply(z, function(a) a$miss[1L]))[1:2]; b <- order(-sapply(z, `[[`, "q95"))[1:3]
  jobs <- c(jobs, lapply(unique(c(a, b)), function(i) z[[i]]))
}
set.seed(20)
for (j in seq_along(jobs)) jobs[[j]]$x <- rmultinom(S, jobs[[j]]$n, jobs[[j]]$p)
# Distinct tables only, so that nothing is solved twice.
todo <- list()
for (j in seq_along(jobs)) {
  z <- jobs[[j]]; key <- apply(z$x, 2L, paste, collapse = " ")
  for (cc in c(2.71, 6)) for (k in unique(key)) {
    i <- which(key == k)
    todo <- c(todo, list(list(j = j, crit = cc, x = z$x[, i[1L]], times = length(i))))
  }
}
r <- mc(todo, function(q) {
  z <- jobs[[q$j]]; d <- z$d[1L]
  t <- em_T(q$x, d, nr = 30L, maxit = 5000L, tol = 1e-7)
  s <- if (t <= q$crit) FALSE else above(q$x, d, q$crit, max_nodes = 3000L)   # EM found a law: no need to solve
  data.frame(j = q$j, crit = q$crit, times = q$times, em = t > q$crit, solver = s)
})
r <- do.call(rbind, r)
saveRDS(r, "cache/search-check.rds")
cat("samples per law:", S, "; share of samples (EM above the cut-off; confirmed; contradicted; not decided by the solver)\n")
for (j in seq_along(jobs)) {
  z <- jobs[[j]]
  cat(sprintf("n = %d, d0 = %.4f, n p = %s\n", z$n, z$d[1L], paste(formatC(z$n * z$p, digits = 3, format = "g"), collapse = " ")))
  for (cc in c(2.71, 6)) {
    q <- r[r$j == j & r$crit == cc, ]; w <- q$times / S
    cat(sprintf("  cut-off %.2f: EM %.3f, confirmed %.3f, contradicted %.3f, undecided %.3f\n", cc, sum(w[q$em]),
                sum(w[q$em & !is.na(q$solver) & q$solver]), sum(w[q$em & !is.na(q$solver) & !q$solver]), sum(w[is.na(q$solver)])))
  }
}
