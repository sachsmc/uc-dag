# Time and completeness for samples near the two-interval example, one core each, no time limit.
suppressMessages(pkgload::load_all("../../../r-pkg", quiet = TRUE))
two <- c(.01, .01, .44, .04, .04, .44, .01, .01)
f <- function(i) {
  set.seed(i); n <- c(3000, 6000, 12000)[i %% 3 + 1]
  t <- system.time(b <- uc_ate_confint(rmultinom(1, n, two)[, 1]))[[3]]
  data.frame(i, n, sec = round(t, 1), ends = all(b$finished[1:2]), points = !any(b$grid$status == "unresolved"),
             complete = b$complete, gaps = nrow(b$gaps), first = paste(round(b$gaps[seq_len(min(1, nrow(b$gaps))), ], 3), collapse = " "))
}
D <- do.call(rbind, parallel::mclapply(1:24, function(i) tryCatch(f(i), error = function(e) stop(i, conditionMessage(e))), mc.cores = 6, mc.preschedule = FALSE))
print(D, row.names = FALSE); print(quantile(D$sec))
