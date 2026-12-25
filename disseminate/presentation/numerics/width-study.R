# How wide are the UC bounds on the ATE? Writes width-study.rds and prints a summary.
#
# Laws are drawn in four scenarios (N each, one seed, drawn before any solving):
#   any        p uniform on the 8-cell simplex. Not every such p fits UC: membership is checked.
#   weak       a UC model: Z-type and Y-type shares uniform on the simplex, and each of the
#              16 type pairs has its own P(X = 0), uniform on [0, 1].
#   strong     the same, but X is a deterministic function of the pair of types (fair coin each).
#   iv         "strong" with Z unaffected by X, so that Z is a valid binary instrument.
# For each law: the Manski, Evans, UC and (if Pearl's inequalities hold) Balke-Pearl intervals.
# UC intervals come from uc_ate_bracket() in default (floating-point) mode. `out` is the outer
# bound, `in` the best effect attained within tolerance. Searches stop at MAX_NODES boxes, not
# at a time limit, so that a rerun gives the same answer; an unfinished search still has a
# valid but possibly loose outer bound, and is counted.
# For the first N_GAP laws of "any" and "strong", uc_ate_bounds() also looks for gaps, and a
# gap counts only when it is confirmed in rational arithmetic between two rational witnesses.
# The grid can miss gaps, so these counts are lower bounds.
#
#   Rscript width-study.R          (WIDTH_JOBS workers, default 4)

here <- dirname(normalizePath(sub("^--file=", "", grep("^--file=", commandArgs(), value = TRUE))))
pkg <- file.path(here, "..", "..", "..", "r-pkg")
suppressMessages(pkgload::load_all(pkg, quiet = TRUE))   # the source, not an installed copy
N <- 500L; N_GAP <- 150L; SEED <- 20261225L; GAP_TOL <- 1e-3; MAX_NODES <- 3000L
JOBS <- as.integer(Sys.getenv("WIDTH_JOBS", "4"))
cells <- c("000", "100", "010", "110", "001", "101", "011", "111")

simplex <- function(k) { x <- rexp(k); x / sum(x) }
types <- .uc_rf_pairs()                     # never, 1 - x, x, always
uc_law <- function(alpha, beta, px0) {      # px0[i, j] = P(X = 0 | Z-type i, Y-type j)
  p <- numeric(8)
  for (i in 1:4) for (j in 1:4) {
    c0 <- uc_idx(0L, types$b0[j], types$b0[i]); c1 <- uc_idx(1L, types$b1[j], types$b1[i])
    p[c0] <- p[c0] + alpha[i] * beta[j] * px0[i, j]
    p[c1] <- p[c1] + alpha[i] * beta[j] * (1 - px0[i, j])
  }
  p / sum(p)
}
draw <- function(scenario) {
  if (scenario == "any") return(list(p = simplex(8), ate = NA_real_))
  alpha <- if (scenario == "iv") { a <- runif(1); c(a, 0, 0, 1 - a) } else simplex(4)
  beta <- simplex(4)
  px0 <- matrix(if (scenario == "weak") runif(16) else rbinom(16, 1, .5), 4, 4)
  list(p = uc_law(alpha, beta, px0), ate = uc_ate_from_beta(beta))
}
set.seed(SEED)
scenarios <- c("any", "weak", "strong", "iv")
jobs <- unlist(lapply(scenarios, function(s) lapply(seq_len(N), function(k) c(list(scenario = s, k = k), draw(s)))),
               recursive = FALSE)

solve_law <- function(j) {
  p <- j$p
  man <- uc_manski_ate_bounds(p); ev <- uc_evans_ate_bounds(p); bp <- uc_balke_pearl_bounds(p)
  lo <- uc_ate_bracket(p, "lower", gap_tol = GAP_TOL, max_nodes = MAX_NODES)
  hi <- uc_ate_bracket(p, "upper", gap_tol = GAP_TOL, max_nodes = MAX_NODES)
  # An attained effect is a witness of membership. Without one, ask the membership check.
  member <- if (is.finite(lo$inner) || is.finite(hi$inner) || j$scenario != "any") "member" else
    uc_membership_check(p, max_nodes = MAX_NODES)$status
  data.frame(scenario = j$scenario, k = j$k, ate = j$ate, member = member,
             manski_lo = man$ate_lo, manski_hi = man$ate_hi, evans_lo = ev$ate_lo, evans_hi = ev$ate_hi,
             iv_lo = bp$ate_lo, iv_hi = bp$ate_hi, uc_lo_out = lo$outer, uc_hi_out = hi$outer,
             uc_lo_in = lo$inner, uc_hi_in = hi$inner, complete = isTRUE(lo$complete) && isTRUE(hi$complete),
             t(setNames(p, paste0("p", cells))))
}
find_gap <- function(j) {
  b <- suppressWarnings(uc_ate_bounds(j$p, grid_n = 41L, gap_tol = GAP_TOL, max_nodes = MAX_NODES))
  g <- if (length(b$certified_gaps)) b$certified_gaps[[which.max(vapply(b$certified_gaps, diff, 0))]] else c(NA, NA)
  data.frame(scenario = j$scenario, k = j$k, status = b$status, disconnected = b$disconnected,
             numerical = length(b$numerical_gaps), gap_lo = g[1], gap_hi = g[2])
}
run <- function(jobs, f) {
  res <- parallel::mclapply(jobs, f, mc.cores = JOBS, mc.preschedule = FALSE)
  bad <- vapply(res, inherits, NA, what = "try-error")
  if (any(bad)) stop(sprintf("%d jobs failed; first: %s", sum(bad), res[[which(bad)[1]]]))
  do.call(rbind, res)
}
started <- Sys.time()
laws <- run(jobs, solve_law)
message(sprintf("%d laws bracketed in %.0f min", nrow(laws), as.numeric(difftime(Sys.time(), started, units = "mins"))))
gaps <- run(Filter(function(j) j$scenario %in% c("any", "strong") && j$k <= N_GAP, jobs), find_gap)

# Vitamin A trial, Balke & Pearl (1997), Table 1. X = took vitamin A, Y = survived, Z = assigned.
vitamin_n <- c(74, 0, 11514, 0, 34, 12, 2385, 9663)
pv <- vitamin_n / sum(vitamin_n)
vit <- uc_ate_bounds(pv, grid_n = 41L)
bpv <- uc_balke_pearl_bounds(pv); mv <- uc_manski_ate_bounds(pv)
stopifnot(abs(bpv$ate_lo + .1946) < 5e-5, abs(bpv$ate_hi - .0054) < 5e-5)   # the published interval
vitamin <- list(n = vitamin_n, iv = c(bpv$ate_lo, bpv$ate_hi), manski = c(mv$ate_lo, mv$ate_hi),
                uc_out = vit$outer, uc_in = vit$inner, complete = vit$complete, gaps = vit$numerical_gaps)

git <- function(...) tryCatch(system2("git", c("-C", shQuote(pkg), ...), stdout = TRUE), error = function(e) NA)
out <- list(laws = laws, gaps = gaps, vitamin = vitamin,
            settings = list(N = N, N_GAP = N_GAP, seed = SEED, gap_tol = GAP_TOL, max_nodes = MAX_NODES),
            provenance = list(revision = git("rev-parse", "HEAD"), r_sources_dirty = length(git("status", "--porcelain", "R")) > 0,
                              minutes = as.numeric(difftime(Sys.time(), started, units = "mins")), session = sessionInfo()))
saveRDS(out, file.path(here, "width-study.rds"))
source(file.path(here, "width-summary.R"))
