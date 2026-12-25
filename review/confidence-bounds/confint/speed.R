suppressMessages(pkgload::load_all("../../../r-pkg", quiet = TRUE))
X <- as.matrix(read.csv("../assessment/rand1000.csv", header = FALSE))
f <- function(k) { t <- system.time(b <- uc_ate_confint(unname(X[k, ])))[[3]]; t0 <- system.time(uc_ate_confint(unname(X[k, ]), grid_n = 0))[[3]]
  data.frame(k, status = b$status, complete = b$complete, gaps = nrow(b$gaps), sec = t, no_grid = t0) }
D <- do.call(rbind, parallel::mclapply(seq_len(nrow(X)), f, mc.cores = 4, mc.preschedule = FALSE))
print(table(D$status, complete = D$complete)); cat("data sets with a gap:", sum(D$gaps > 0), "\n")
print(round(sapply(D[c("sec", "no_grid")], quantile, c(.5, .75, .9, .95, 1)), 2))
