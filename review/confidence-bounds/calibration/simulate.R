# Distribution of T(d) at the laws of laws.R: at the true effect, at the ends of the identified set, at the ends of gaps
# and at isolated effects. 10,000 samples per row with EM; then 30 of them by bisection with the package solver.
# "set" is the largest T(d) over the listed effects and nine more between the ends that the law allows.
source("common.R"); source("laws.R")
R <- 10000; cuts <- c(2.71, 5.99, 8, 14.07)
jobs <- list()
for (n in c(200, 1000, 5000)) for (l in study_laws(n)) jobs <- c(jobs, list(c(l, n = n)))
t0 <- proc.time()[[3L]]
r <- mc(jobs, function(j) {
  set.seed(31)
  x <- rmultinom(R, j$n, j$p); key <- apply(x, 2L, paste, collapse = " "); k <- !duplicated(key); m <- match(key, key[k])
  grid <- setdiff(seq(min(j$d), max(j$d), length.out = 11L), j$d)
  P <- lapply(c(j$d, grid), function(d) near_par(j$p, d))
  fits <- sapply(P, attr, "T") * j$n / 1000               # LR between the law and the nearest law with effect d
  own <- c(rep(TRUE, length(j$d)), fits[-seq_along(j$d)] < 1e-4)
  T <- mapply(function(d, s) em_T(x[, k, drop = FALSE], d, matrix(s, 24L), nr = 6L, tol = 1e-6)[m], c(j$d, grid)[own], P[own])
  T <- matrix(T, R)
  one <- function(t) c(zero = mean(t < 0.001), sapply(cuts, function(cc) mean(t > cc)), sort(t)[ceiling(c(.95, .99) * R)])
  a <- rbind(t(apply(T[, seq_along(j$d), drop = FALSE], 2L, one)), one(apply(T, 1L, max)))
  colnames(a) <- c("zero", paste0("miss_", cuts), "q95", "q99")
  lr <- lr0(x, j$p)
  list(tab = data.frame(law = j$name, n = j$n, d = c(round(j$d, 4), NA), what = c(j$what, sprintf("set (%d effects)", ncol(T))),
                        a, fit = signif(c(fits[seq_along(j$d)], NA), 1)),
       region = sort(lr)[.95 * R], x = x[, 1:30], T = T[1:30, seq_along(j$d), drop = FALSE])
})
tab <- do.call(rbind, lapply(r, `[[`, "tab"))
options(width = 200)
cat(sprintf("%d samples per row, EM [%.0f s]. zero: share with T < 0.001; miss: share above the cut-off; fit: LR distance of the law from effect d\n", R, proc.time()[[3L]] - t0))
num <- sapply(tab, is.numeric) & names(tab) != "fit"
print(cbind(replace(tab, num, lapply(tab[num], round, 4))), row.names = FALSE)
cat("Monte Carlo standard error of a share near 0.05:", signif(sqrt(.05 * .95 / R), 2), "\n")
cat("95% quantile of LR(p) at the same laws: ", paste(round(range(sapply(r, `[[`, "region")), 2), collapse = " to "), "\n\n")

# The solver, n = 1000 only.
todo <- list()
for (i in which(sapply(jobs, `[[`, "n") == 1000)) for (e in seq_along(jobs[[i]]$d)) for (s in 1:30) {
  todo <- c(todo, list(list(law = jobs[[i]]$name, d = jobs[[i]]$d[e], x = r[[i]]$x[, s], em = r[[i]]$T[s, e])))
}
t0 <- proc.time()[[3L]]
v <- do.call(rbind, mc(todo, function(q) {
  s <- if (q$em < 0.05) {                                  # confirm "not above 0.05" with one search
    a <- above(q$x, q$d, 0.05, max_nodes = 1000L); c(0, if (isFALSE(a)) 0.05 else Inf, is.na(a))
  } else solver_T(q$x, q$d, q$em + 1, tol = 0.05, max_nodes = 1000L)
  data.frame(law = q$law, em = q$em, lo = s[[1L]], hi = s[[2L]], unfinished = s[[3L]])
}))
saveRDS(list(tab = tab, solver = v), "cache/simulate.rds")
cat(sprintf("Package solver, bisection to 0.05, n = 1000: %d cases [%.0f s]\n", nrow(v), proc.time()[[3L]] - t0))
f <- v$unfinished == 0
cat("  finished:", sum(f), "; EM above the solver's interval by more than 0.01:", sum(v$em[f] > v$hi[f] + 0.01),
    "; below it by more than 0.001:", sum(v$em < v$lo - 1e-3), "(all cases)\n  unfinished, by law:\n")
print(table(v$law, ifelse(f, "finished", "unfinished")))
