# The R prototype (lpSolve, dense LPs rebuilt at every node) on the same random data sets as exp3.py
src <- readLines("../probe-fast.R"); owd <- setwd(".."); eval(parse(text = src[seq_len(grep("^laws <- list", src) - 1)])); setwd(owd)
X <- as.matrix(read.csv("rand1000.csv", header = FALSE))
r <- parallel::mclapply(seq_len(nrow(X)), function(k) { t0 <- proc.time()[["elapsed"]]; x <- X[k, ]; N <- sum(x)
  a <- tryCatch(fast(x / N, N, "lower", gap_tol = 5e-3, max_nodes = 400L), error = function(e) NULL); b <- tryCatch(fast(x / N, N, "upper", gap_tol = 5e-3, max_nodes = 400L), error = function(e) NULL)
  if (is.null(a) || is.null(b)) return(data.frame(k = k, lo = NA, hi = NA, done = NA, sec = proc.time()[["elapsed"]] - t0))
  data.frame(k = k, lo = a$outer, hi = b$outer, done = a$complete && b$complete, sec = proc.time()[["elapsed"]] - t0) }, mc.cores = 14, mc.preschedule = FALSE)
r <- do.call(rbind, r); write.csv(r, "rand1000-R.csv", row.names = FALSE)
cat("R prototype, 56 data sets, n = 1000, target 0.005, at most 400 nodes per side\n"); print(quantile(r$sec, c(.5, .9, 1))); cat("finished:", sum(r$done, na.rm = TRUE), " errors:", sum(is.na(r$done)), "\n")
