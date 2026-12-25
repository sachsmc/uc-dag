suppressMessages(pkgload::load_all("../../../r-pkg", quiet = TRUE))
A <- "../assessment/"
X <- as.matrix(read.csv(paste0(A, "rand1000.csv"), header = FALSE)); R <- read.csv(paste0(A, "rand1000-R.csv"))
out <- "speed.csv"
D <- do.call(rbind, lapply(seq_len(nrow(X)), function(k) { r <- uc_confidence_region(X[k, ], .95, "lr_chisq")
  do.call(rbind, lapply(c("lower", "upper"), function(s) { t <- system.time(b <- .uc_region_bracket(r, s))[[3]]
    data.frame(k = k, side = s, outer = b$outer, inner = b$inner, complete = b$complete, nodes = b$nodes, lps = b$lps, tan = b$tangents, fail = b$lp_failures, sec = t, ref = R[k, if (s == "lower") "lo" else "hi"], refdone = R$done[k]) })) }))
write.csv(D, out, row.names = FALSE)
S <- aggregate(cbind(sec, nodes, lps) ~ k, D, sum); S$complete <- tapply(D$complete, D$k, all)
print(round(quantile(S$sec, c(0, .25, .5, .75, .9, .95, 1)), 3)); print(S[order(-S$sec), ][1:12, ], row.names = FALSE)
cat("unfinished data sets:", S$k[!S$complete], "\n"); print(D[!D$complete, ])
b <- D[D$complete & D$refdone, ]; cat("max |outer - R prototype| where both finished:", max(abs(b$outer - b$ref)), "of", nrow(b), "\n"); print(D[which(abs(D$outer - D$ref) > .006), ])
cat("us per LP", 1e6 * sum(D$sec) / sum(D$lps), " LP failures", sum(D$fail), "\n")
