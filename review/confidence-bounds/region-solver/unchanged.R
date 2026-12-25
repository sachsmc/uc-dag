# Rscript unchanged.R <path to r-pkg> <output .rds>: exported functions on the examples of test-ate.R
a <- commandArgs(TRUE); suppressMessages(pkgload::load_all(a[1], quiet = TRUE)); options(ucbinary.warn_exact_double = FALSE)
q <- gmp::as.bigq; p4545 <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0); p <- q(c(1, 1, 44, 4, 4, 44, 1, 1), 100)
p2 <- c(0.25, 0, 0, 0.25, 0, 0.25, 0, 0.25); td <- uc_sample_true(15L, alpha_shape = 0.3, seed = 7L)
r <- list(uc_ate_bounds(p4545), lapply(c(-.4, -.8, 0), function(d) uc_ate_feasible(p4545, d)),
          uc_ate_gap_certify(p, q(-3, 4) + q(1, 1000), q(-1, 4) - q(1, 1000), exact = TRUE),
          uc_ate_gap_certify(p, q(1, 44) + q(1, 1000), q(1), exact = TRUE), td,
          uc_ate_bracket(td[[12]]$p, "upper"), uc_ate_bracket(td[[3]]$p, "lower"), uc_evans_ate_bounds(td[[3]]$p),
          lapply(c(1e-2, 1e-4), function(g) list(uc_ate_bracket(td[[3]]$p, "upper", gap_tol = g),
            uc_ate_bracket(td[[6]]$p, "upper", gap_tol = g), uc_ate_bracket(td[[11]]$p, "lower", gap_tol = g))),
          uc_ate_bracket(p2, "upper", max_nodes = 50L), uc_ate_bracket(p2, "lower", max_nodes = 0L),
          suppressWarnings(uc_ate_bounds(p2, max_nodes = 500L)), uc_ate_bounds(uc_dist(0, 0, 0.80, 0.10, 0.05, 0.05, 0, 0)))
# Elapsed times differ between runs.
strip <- function(z) {
  if (!is.list(z) || is.data.frame(z)) return(z)
  if (!is.null(names(z))) z <- z[!grepl("^(time|seconds|elapsed)", names(z))]
  lapply(z, strip)
}
r <- strip(r)
cat("examples", length(r), " values", length(unlist(r)), "\n")
saveRDS(r, a[2])
