# Run from review/confidence-bounds/: Rscript probe-fast.R
# Cheaper handling of the likelihood region: few tangent rounds at ordinary nodes, many only at the root and for incumbents.
src <- readLines("probe.R")
eval(parse(text = src[seq_len(grep("^laws <- list", src) - 1)]))
code <- deparse(bracket, width.cutoff = 500)
code <- sub("solve_box <- function(box) {", "solve_box <- function(box, rounds = 2L) {", code, fixed = TRUE)
code <- sub("for (it in 1:60) {", "for (it in 0:rounds) {", code, fixed = TRUE)
code <- sub("crit * (1 + 1e-04)", "crit * (1 + 1e-3)", code, fixed = TRUE)
code <- sub("ct <- tangent(", "if (it == rounds) return(if (rounds > 2L) list(status = 9L) else r); ct <- tangent(", code, fixed = TRUE)
code <- sub("r0 <- solve_box(boxes[[1]])", "r0 <- solve_box(boxes[[1]], 80L)", code, fixed = TRUE)
code <- sub("solve_box(b)", "solve_box(b, 40L)", code, fixed = TRUE)
stopifnot(sum(grepl("80L", code)) == 1, sum(grepl("40L", code)) == 1, sum(grepl("0:rounds", code)) == 1, sum(grepl("it == rounds", code)) == 1)
fast <- eval(parse(text = code))
laws <- list(pStar = c(.36, .01, .09, .04, .04, .09, .01, .36), two_int = c(.01, .01, .44, .04, .04, .44, .01, .01), uc_not_iv = c(.25, .25, .25, 0, 0, 0, 0, .25))
jobs <- list(); for (l in names(laws)) for (N in c(200, 1000)) jobs[[length(jobs) + 1]] <- list(l = l, N = N)
r <- parallel::mclapply(jobs, function(j) { t0 <- proc.time()[["elapsed"]]; p <- laws[[j$l]]
  a <- fast(p, j$N, "lower"); b <- fast(p, j$N, "upper")
  data.frame(law = j$l, N = j$N, lo = a$outer, hi = b$outer, lo_in = a$inner, hi_in = b$inner, nodes = a$nodes + b$nodes, lps = a$lps + b$lps,
             cuts = a$cuts + b$cuts, done = a$complete && b$complete, sec = proc.time()[["elapsed"]] - t0) }, mc.cores = 6, mc.preschedule = FALSE)
options(width = 180); print(do.call(rbind, r), digits = 4)
