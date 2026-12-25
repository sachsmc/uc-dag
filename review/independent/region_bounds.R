# R side of the three-way comparison for card C4.
# Usage: Rscript region_bounds.R <cases_raw.csv> <out.csv>
# Reads name, source, method and the eight counts; writes the cut-off and both brackets.
suppressMessages(pkgload::load_all("../../r-pkg", quiet = TRUE))
a <- commandArgs(TRUE)
d <- read.csv(a[1], stringsAsFactors = FALSE)
cells <- c("p000", "p100", "p010", "p110", "p001", "p101", "p011", "p111")
out <- vector("list", 2L * nrow(d))
k <- 0L
for (i in seq_len(nrow(d))) {
  x <- as.numeric(d[i, cells])
  r <- uc_confidence_region(x, .95, d$method[i])
  for (s in c("lower", "upper")) {
    t <- system.time(b <- .uc_region_bracket(r, s, gap_tol = 1e-3))[[3]]
    k <- k + 1L
    out[[k]] <- data.frame(name = d$name[i], source = d$source[i], method = d$method[i],
                           crit = r$critical_value, side = s, outer = b$outer, inner = b$inner,
                           status = b$status, complete = b$complete, nodes = b$nodes, lps = b$lps,
                           sec = round(t, 3), stringsAsFactors = FALSE)
  }
  if (i %% 10L == 0L) cat("case", i, "of", nrow(d), "\n")
}
o <- do.call(rbind, out)
write.csv(o, a[2], row.names = FALSE)
cat("bounds:", nrow(o), "  finished:", sum(o$complete), "  no compatible law:",
    sum(o$status == "no_compatible_law"), "  unresolved:", sum(o$status == "unresolved"), "\n")
