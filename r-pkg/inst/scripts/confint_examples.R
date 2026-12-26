# ==============================================================================
# confint_examples.R — the examples of the "confidence-bounds" vignette
#
# Runs uc_ate_confint() at its default settings and stores the results in
# inst/extdata/uc_confint_examples.rds, which the vignette and the slides read:
#   pstar     the law pStar at n = 1000, for the UC, IV and no-assumption models;
#   two       the two-interval law at several n, to see when the gap appears;
#   not_uc    a law that does not fit the UC graph, at several n;
#   vita      the vitamin A trial (Balke and Pearl 1997, Table 1). Villages were
#             randomized, not children, so these sets ignore the clustering;
#   exact     the two-interval law at n = 5000 with proofs in rational arithmetic,
#             each checked again with uc_check_proof();
#   power     how often samples from the law of `not_uc` reject the UC graph.
# In the first three and in `exact` the counts are n * p, not sampled. All results except
# the proofs are floating point. Searches that did not finish keep complete = FALSE.
#
# Usage (from r-pkg/, the package root):
#   UC_BENCH_JOBS=8 Rscript inst/scripts/confint_examples.R
# No time limit is used, so the results do not depend on the speed of the computer.
# ==============================================================================

if (!exists("uc_ate_confint", mode = "function")) {
  if (file.exists("DESCRIPTION") && requireNamespace("pkgload", quietly = TRUE)) {
    pkgload::load_all(".", quiet = TRUE)
  } else {
    library(ucbinary)
  }
}

uc_example_laws <- function() {
  list(pstar = c(.36, .01, .09, .04, .04, .09, .01, .36),
       two = c(.01, .01, .44, .04, .04, .44, .01, .01),
       not_uc = c(0, 0, .40, .05, .05, .50, 0, 0),
       vita = c(74, 0, 11514, 0, 34, 12, 2385, 9663) / 23682)
}

.ex_run <- function(law, n, model = "uc", exact = FALSE) {
  t0 <- proc.time()[["elapsed"]]
  b <- uc_ate_confint(round(n * uc_example_laws()[[law]]), model = model, exact = exact)
  b$seconds <- proc.time()[["elapsed"]] - t0
  if (exact) b$exact$replayed <- vapply(b$exact$proofs, function(p) uc_check_proof(p)$valid, logical(1))
  b
}

# Status of the set for one sample from the law of `not_uc`.
.ex_reject <- function(n, k) {
  set.seed(990000L + n + k)
  b <- uc_ate_confint(rmultinom(1L, n, uc_example_laws()$not_uc)[, 1L], grid_n = 0L)
  data.frame(n = n, sample = k, status = b$status, complete = b$complete)
}

.ex_map <- function(x, f) {
  jobs <- as.integer(Sys.getenv("UC_BENCH_JOBS", "1"))
  if (is.na(jobs) || jobs < 1L) stop("UC_BENCH_JOBS must be a positive integer.")
  if (jobs == 1L || .Platform$OS.type == "windows") return(lapply(x, f))
  out <- parallel::mclapply(x, f, mc.cores = jobs, mc.preschedule = FALSE)
  if (any(vapply(out, function(o) is.null(o) || inherits(o, "try-error"), logical(1)))) {
    stop("A worker failed. Rerun with UC_BENCH_JOBS=1.")
  }
  out
}

.ex_manifest <- function() {
  script <- "inst/scripts/confint_examples.R"
  git <- function(...) system2("git", c(...), stdout = TRUE, stderr = FALSE)
  local <- file.exists(script) && nzchar(Sys.which("git"))
  packages <- c("ucbinary", "highs", "gmp")
  list(created = Sys.time(), revision = if (local) git("rev-parse", "HEAD") else NA_character_,
       # TRUE when the package code differs from the recorded revision.
       dirty = if (local) length(git("status", "--porcelain", "--", "R")) > 0L else NA,
       r = R.version.string, platform = R.version$platform,
       packages = vapply(packages, function(p) as.character(utils::packageVersion(p)), ""))
}

uc_example_all <- function(n_two = c(500, 1000, 2000, 3000, 4000, 5000, 10000, 20000),
                           n_not_uc = c(1000, 5000, 10000, 12000, 14000, 20000),
                           n_power = c(1000, 5000, 10000, 20000), reps = 200L,
                           cache = Sys.getenv("UC_EXAMPLES_CACHE",
                                              file.path("inst", "extdata", "uc_confint_examples.rds"))) {
  models <- c("uc", "iv", "none")
  jobs <- c(lapply(models, function(m) list("pstar", 1000, m)), lapply(n_two, function(n) list("two", n)),
            lapply(n_not_uc, function(n) list("not_uc", n)), lapply(models, function(m) list("vita", 23682, m)),
            list(list("two", 5000, "uc", TRUE)))
  out <- .ex_map(jobs, function(j) do.call(.ex_run, j))
  part <- function(k, names) setNames(out[k], names)
  at <- cumsum(c(3, length(n_two), length(n_not_uc), 3))
  samples <- expand.grid(k = seq_len(reps), n = n_power)
  power <- do.call(rbind, .ex_map(seq_len(nrow(samples)), function(i) .ex_reject(samples$n[i], samples$k[i])))
  res <- list(laws = uc_example_laws(), pstar = part(1:3, models), two = part((at[1] + 1):at[2], n_two),
              not_uc = part((at[2] + 1):at[3], n_not_uc), vita = part((at[3] + 1):at[4], models),
              exact = out[[at[4] + 1]], power = power, provenance = .ex_manifest())
  dir.create(dirname(cache), showWarnings = FALSE, recursive = TRUE)
  saveRDS(res, cache, compress = "xz")
  invisible(res)
}

if (sys.nframe() == 0L) uc_example_all()
