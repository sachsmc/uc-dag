# =============================================================================
# confint_simulation.R — coverage and width of the confidence sets (card C5)
#
# For each law and sample size, samples are drawn from the law, a confidence
# region for p is built for each method, and uc_ate_confint() is run with
# grid_n = 0 (interval only; the plug-in bounds come with the call). If the
# true p is in the region, the set covers the identified set and the true
# effect, so coverage is counted on all samples and only samples with p outside
# the region need solving for that count. Width, rejection and unfinished
# searches are counted on a solved subsample plus every outside sample.
# For the two-interval law the midpoint of the gap (-0.5) is tested with one
# bracket call per solved sample, and a small subsample is run with the full
# gap search (grid_n = 21) to compare set width and set coverage.
#
# Timing probe (5 samples per setting, one core): median 0.1-2.5 s per
# interval for most laws, about 5 s for the quarter law and 6 s for uc4;
# midpoint bracket 0.03-0.5 s; full gap search 18-59 s. Planned total before
# the run: about 800 solves per (law, n) job and 30 jobs, roughly 17-25
# core-hours, about 1.5-2 h wall on 16 cores with UC_BENCH_JOBS.
#
# Rare-cell law: the symmetric law with seven cells of expected count 2.87
# (ASSESSMENT, Section 1) is not in UC for any choice of the large cell
# (uc_membership_check, n = 200 and 1000); 12,000 uc_sample_true() draws give
# at most five cells with expected count in [1.5, 5] at n = 200, and
# optimisation over alpha, beta and the kernels reaches six cells near 3 with
# the seventh near 0.1-1.0. No law with seven cells near 3 in UC was found.
# The symmetric law is therefore included only as a non-UC stress case for
# region coverage and model rejection.
#
# Usage (from r-pkg/, the package root):
#   UC_BENCH_JOBS=16 Rscript inst/scripts/confint_simulation.R
# This loads the package source with pkgload::load_all() (or the installed
# ucbinary if pkgload is not available). Functions can also be sourced into a
# session with ucbinary attached; uc_sim_all(reps = ...) takes smaller
# repetitions for a smoke test. No time limit is used inside the solver, only
# the default node limit, so reruns agree. Each job sets its own seed, so the
# result does not depend on the number of workers.
# =============================================================================

if (!exists("uc_ate_confint", mode = "function")) {
  if (file.exists("DESCRIPTION") && requireNamespace("pkgload", quietly = TRUE)) {
    pkgload::load_all(".", quiet = TRUE)
  } else {
    library(ucbinary)
  }
}

.sim_cells <- c("p000", "p100", "p010", "p110", "p001", "p101", "p011", "p111")
.sim_no_gaps <- matrix(numeric(0), 0L, 2L, dimnames = list(NULL, c("lower", "upper")))

uc_sim_laws <- function() {
  draws <- uc_sample_true(6L, alpha_shape = 0.2, seed = 20261225L)
  laws <- list(
    list(name = "pStar", p = c(.36, .01, .09, .04, .04, .09, .01, .36), ate = NA_real_,
         source = "pStar; UC identified set [-0.2, 0.8] (Lean)"),
    list(name = "two_interval", p = c(.01, .01, .44, .04, .04, .44, .01, .01), ate = NA_real_,
         source = "p_w with w = 0.01; pieces from ate_family.R formulas"),
    list(name = "vitA", p = c(74, 0, 11514, 0, 34, 12, 2385, 9663) / 23682, ate = NA_real_,
         source = "vitamin A trial proportions; illustration only (clustered)"),
    list(name = "quarter", p = c(.25, .25, .25, 0, 0, 0, 0, .25), ate = 0,
         source = "only compatible effect is 0 (ASSESSMENT, Section 1)")
  )
  for (i in 1:6) {
    laws[[length(laws) + 1L]] <- list(name = paste0("uc", i), p = as.numeric(draws[[i]]$p),
                                       ate = draws[[i]]$ate,
                                       source = sprintf("uc_sample_true(6, 0.2, seed = 20261225)[[%d]]", i))
  }
  laws
}

uc_sim_rare_law <- function(n, lambda = 2.87) c(1 - 7 * lambda / n, rep(lambda / n, 7))

uc_sim_identified <- function(p, name) {
  pieces <- switch(name,
    two_interval = matrix(c(-37 / 44, -3 / 4, -1 / 4, 1 / 44), 2L, 2L, byrow = TRUE,
                          dimnames = list(NULL, c("lower", "upper"))),
    quarter = matrix(c(0, 0), 1L, 2L, dimnames = list(NULL, c("lower", "upper"))),
    NULL)
  if (!is.null(pieces)) return(list(pieces = pieces, via = "analytic"))
  b <- uc_ate_bounds(as.numeric(p), grid_n = 0L)
  if (!isTRUE(b$complete) || b$status != "member") {
    warning(sprintf("identified set for %s: status %s, complete %s; inner ends used", name, b$status, b$complete))
  }
  list(pieces = matrix(b$inner, 1L, 2L, dimnames = list(NULL, c("lower", "upper"))), via = "uc_ate_bounds inner")
}

.sim_covers_pieces <- function(interval, pieces, tol = 1e-6) {
  if (anyNA(interval) || !length(pieces)) return(FALSE)
  all(interval[1L] <= pieces[, 1L] + tol) && all(interval[2L] >= pieces[, 2L] - tol)
}

.sim_set_covers <- function(interval, pieces, gaps, tol = 1e-6) {
  if (anyNA(interval) || !length(pieces)) return(FALSE)
  if (!.sim_covers_pieces(interval, pieces, tol)) return(FALSE)
  if (!nrow(gaps)) return(TRUE)
  !any(vapply(seq_len(nrow(gaps)), function(k) any(gaps[k, 1L] < pieces[, 2L] - tol & gaps[k, 2L] > pieces[, 1L] + tol), logical(1)))
}

.sim_solve <- function(counts, method, grid_n = 0L) {
  t0 <- proc.time()[["elapsed"]]
  r <- tryCatch(suppressMessages(uc_ate_confint(counts, region = method, grid_n = grid_n)),
                error = function(e) e)
  dt <- proc.time()[["elapsed"]] - t0
  if (inherits(r, "error")) {
    return(list(status = "error", complete = FALSE, finished_lower = FALSE, finished_upper = FALSE,
                interval = c(NA_real_, NA_real_), estimate = c(NA_real_, NA_real_),
                estimate_na = TRUE, n_gaps = 0L, set_width = NA_real_, gaps = .sim_no_gaps, seconds = dt,
                error = conditionMessage(r), region_method = NA_character_))
  }
  list(status = r$status, complete = r$complete,
       finished_lower = unname(r$finished["lower"]), finished_upper = unname(r$finished["upper"]),
       interval = unname(r$interval), estimate = unname(r$estimate),
       estimate_na = anyNA(r$estimate), n_gaps = nrow(r$gaps),
       set_width = if (nrow(r$set)) sum(r$set[, 2L] - r$set[, 1L]) else 0, gaps = r$gaps, seconds = dt,
       error = NA_character_, region_method = r$region$method)
}

uc_sim_job <- function(law, n, seed, level = 0.95, reps_full = 1000L, reps_solve = 200L,
                       reps_full_finite = 300L, reps_solve_finite = 100L, max_nodes = 4000L) {
  if (is.null(law$pieces)) stop("law$pieces is missing; build laws with uc_sim_all().")
  if (is.null(law$in_uc)) law$in_uc <- TRUE
  p <- if (!is.null(law$rare)) uc_sim_rare_law(n) else law$p
  set.seed(seed)
  counts_mat <- rmultinom(reps_full, n, p)
  methods <- c("lr", "lr_chisq", "box", "lr_finite")
  summaries <- list(); solved <- list()
  for (method in methods) {
    rf <- if (method == "lr_finite") reps_full_finite else reps_full
    rs <- if (method == "lr_finite") reps_solve_finite else reps_solve
    regions <- vector("list", rf); inside <- logical(rf)
    for (i in seq_len(rf)) {
      regions[[i]] <- suppressMessages(uc_confidence_region(as.numeric(counts_mat[, i]), level, method))
      inside[i] <- .uc_region_contains(regions[[i]], p)
    }
    idx <- sort(unique(c(seq_len(min(rs, rf)), which(!inside))))
    rows <- do.call(rbind, lapply(idx, function(i) {
      counts <- as.numeric(counts_mat[, i])
      s <- .sim_solve(counts, method)
      mid <- NA_character_
      if (law$name == "two_interval") {
        b <- tryCatch(.uc_region_bracket(regions[[i]], "upper", ate_range = c(-.5, -.5)), error = function(e) e)
        mid <- if (inherits(b, "error")) paste("error:", conditionMessage(b)) else b$status
      }
      data.frame(sample = i, in_region = inside[i], status = s$status, complete = s$complete,
                 finished_lower = s$finished_lower, finished_upper = s$finished_upper,
                 lo = s$interval[1L], hi = s$interval[2L],
                 width = if (anyNA(s$interval)) NA_real_ else diff(s$interval),
                 est_lo = s$estimate[1L], est_hi = s$estimate[2L], estimate_na = s$estimate_na,
                 gap_mid = mid, seconds = s$seconds, error = s$error,
                 region_method = s$region_method, stringsAsFactors = FALSE)
    }))
    rows$cov_pieces <- mapply(function(lo, hi) .sim_covers_pieces(c(lo, hi), law$pieces), rows$lo, rows$hi)
    rows$cov_ate <- if (is.na(law$ate)) NA else
      mapply(function(lo, hi) !is.na(lo) && lo <= law$ate + 1e-6 && hi >= law$ate - 1e-6, rows$lo, rows$hi)
    rows$plug_cov_pieces <- if (law$in_uc == FALSE) NA else
      mapply(function(lo, hi) .sim_covers_pieces(c(lo, hi), law$pieces), rows$est_lo, rows$est_hi)
    rows$plug_cov_ate <- if (is.na(law$ate)) NA else
      mapply(function(lo, hi) !is.na(lo) && lo <= law$ate + 1e-6 && hi >= law$ate - 1e-6, rows$est_lo, rows$est_hi)
    solved[[method]] <- cbind(law = law$name, n = n, method = method, rows)
    cov <- if (law$in_uc == FALSE) NA_real_ else {
      x <- rep(TRUE, rf); x[idx] <- rows$cov_pieces; mean(x)
    }
    cov_ate <- if (is.na(law$ate)) NA_real_ else {
      x <- rep(TRUE, rf); x[idx] <- rows$cov_ate; mean(x)
    }
    first <- rows$sample <= rs
    summaries[[method]] <- data.frame(
      law = law$name, n = n, method = method, reps_full = rf, reps_solve = sum(first),
      region_cover = mean(inside), n_outside = sum(!inside),
      cov_pieces = cov, cov_ate = cov_ate,
      mcse = if (is.na(cov)) NA_real_ else sqrt(cov * (1 - cov) / rf),
      mean_width = mean(rows$width[first], na.rm = TRUE),
      median_width = stats::median(rows$width[first], na.rm = TRUE),
      width_true = if (law$in_uc == FALSE) NA_real_ else sum(law$pieces[, 2L] - law$pieces[, 1L]),
      reject_share = mean(rows$status[first] == "model_rejected"),
      unresolved_share = mean(rows$status[first] == "unresolved"),
      unfinished_share = mean(!rows$complete[first]),
      error_count = sum(rows$status == "error"),
      plugin_na_share = mean(rows$estimate_na[first]),
      plugin_cov_pieces = if (law$in_uc == FALSE) NA_real_ else mean(rows$plug_cov_pieces[first]),
      plugin_cov_ate = if (is.na(law$ate)) NA_real_ else mean(rows$plug_cov_ate[first]),
      gap_mid_share = if (law$name == "two_interval") mean(rows$gap_mid[first] == "excluded") else NA_real_,
      mean_seconds = mean(rows$seconds[first]),
      stringsAsFactors = FALSE)
  }
  list(summary = do.call(rbind, summaries), solved = solved)
}

uc_sim_gapcheck <- function(law, n, seed, reps = 8L, level = 0.95, grid_n = 21L) {
  set.seed(seed)
  p <- law$p
  rows <- do.call(rbind, lapply(seq_len(reps), function(i) {
    counts <- as.numeric(rmultinom(1, n, p))
    s <- .sim_solve(counts, "lr", grid_n = grid_n)
    data.frame(law = law$name, n = n, sample = i, status = s$status, complete = s$complete,
               lo = s$interval[1L], hi = s$interval[2L], width = s$set_width,
               interval_width = if (anyNA(s$interval)) NA_real_ else diff(s$interval),
               n_gaps = s$n_gaps, seconds = s$seconds, error = s$error,
               cov_set = .sim_set_covers(s$interval, law$pieces, s$gaps),
               cov_interval = .sim_covers_pieces(s$interval, law$pieces),
               stringsAsFactors = FALSE)
  }))
  rows
}

.sim_manifest <- function() {
  script <- "inst/scripts/confint_simulation.R"
  source <- if (file.exists(script)) {
    tools::md5sum(c(list.files("R", full.names = TRUE), "DESCRIPTION", script))
  } else NULL
  revision <- if (length(source) && nzchar(Sys.which("git"))) {
    out <- system2("git", c("rev-parse", "HEAD"), stdout = TRUE, stderr = FALSE)
    if (length(out) == 1L) out else NA_character_
  } else NA_character_
  dirty <- if (!is.na(revision)) {
    length(system2("git", c("status", "--porcelain", "--", "R", "DESCRIPTION", script),
                   stdout = TRUE, stderr = FALSE)) > 0L
  } else NA
  packages <- c("ucbinary", "highs", "gmp", "rcdd", "lpSolve")
  pkgs <- vapply(packages, function(p) if (requireNamespace(p, quietly = TRUE)) as.character(packageVersion(p)) else NA_character_, "")
  list(created = Sys.time(), revision = revision, dirty = dirty, source_md5 = source,
       r = R.version.string, platform = R.version$platform,
       packages = setNames(pkgs, packages), session = sessionInfo())
}

.sim_map <- function(x, f) {
  jobs <- as.integer(Sys.getenv("UC_BENCH_JOBS", "1"))
  if (is.na(jobs) || jobs < 1L) stop("UC_BENCH_JOBS must be a positive integer.")
  if (jobs == 1L || .Platform$OS.type == "windows") return(lapply(x, f))
  out <- parallel::mclapply(x, f, mc.cores = jobs, mc.set.seed = FALSE)
  if (any(vapply(out, function(o) is.null(o) || inherits(o, "try-error"), logical(1)))) {
    stop("A worker failed. Rerun with UC_BENCH_JOBS=1.")
  }
  out
}

uc_sim_all <- function(level = 0.95, ns = c(200L, 1000L, 5000L),
                       reps_full = 1000L, reps_solve = 200L,
                       reps_full_finite = 300L, reps_solve_finite = 100L, gap_reps = 8L,
                       two_gap_reps = 30L,
                       cache = Sys.getenv("UC_SIM_CACHE", file.path("inst", "extdata", "uc_confint_simulation.rds"))) {
  stamp <- function(msg) message(sprintf("[%s] %s", format(Sys.time(), "%H:%M:%S"), msg))
  t0 <- proc.time()[["elapsed"]]
  laws <- uc_sim_laws()
  stamp("identified sets at the true laws ...")
  all_laws <- c(laws, list(list(name = "rare_cells", p = NULL, ate = NA_real_, rare = TRUE,
                                in_uc = FALSE, source = "seven cells of expected count 2.87, large cell p000; NOT in UC")))
  for (i in seq_along(all_laws)) {
    if (isTRUE(all_laws[[i]]$in_uc == FALSE)) {
      all_laws[[i]]$pieces <- matrix(numeric(0), 0L, 2L)
      next
    }
    id <- uc_sim_identified(all_laws[[i]]$p, all_laws[[i]]$name)
    all_laws[[i]]$pieces <- id$pieces; all_laws[[i]]$identified_via <- id$via; all_laws[[i]]$in_uc <- TRUE
  }
  jobs <- list()
  k <- 0L
  for (li in seq_along(all_laws)) for (ni in seq_along(ns)) {
    k <- k + 1L
    jobs[[k]] <- list(law = all_laws[[li]], n = ns[ni], seed = 770000L + 1000L * li + ni)
  }
  stamp(sprintf("%d (law, n) jobs ...", length(jobs)))
  out <- .sim_map(jobs, function(j) uc_sim_job(j$law, j$n, j$seed, level, reps_full, reps_solve,
                                               reps_full_finite, reps_solve_finite))
  summaries <- do.call(rbind, lapply(out, `[[`, "summary"))
  solved <- do.call(rbind, lapply(out, function(o) do.call(rbind, o$solved)))
  stamp("gap check: full gap search on a subsample ...")
  gap_jobs <- list()
  for (law in all_laws) {
    if (isTRUE(law$in_uc == FALSE)) next
    for (ni in seq_along(ns)) {
      gap_jobs[[length(gap_jobs) + 1L]] <- list(law = law, n = ns[ni],
                                                seed = 880000L + 100L * match(law$name, vapply(all_laws, `[[`, "", "name")) + ni,
                                                reps = if (law$name == "two_interval") two_gap_reps else gap_reps)
    }
  }
  gap_out <- .sim_map(gap_jobs, function(j) uc_sim_gapcheck(j$law, j$n, j$seed, j$reps, level))
  gapcheck <- do.call(rbind, gap_out)
  stamp(sprintf("done in %.0f s", proc.time()[["elapsed"]] - t0))
  laws_df <- do.call(rbind, lapply(all_laws, function(l) data.frame(
    law = l$name, source = l$source, ate = l$ate, in_uc = isTRUE(l$in_uc),
    pieces = paste(vapply(seq_len(nrow(l$pieces)), function(k) sprintf("[%.4f, %.4f]", l$pieces[k, 1L], l$pieces[k, 2L]), ""), collapse = " "),
    width_true = if (nrow(l$pieces)) sum(l$pieces[, 2L] - l$pieces[, 1L]) else NA_real_,
    identified_via = if (is.null(l$identified_via)) NA_character_ else l$identified_via,
    stringsAsFactors = FALSE)))
  res <- list(settings = list(level = level, ns = ns, methods = c("lr", "lr_chisq", "box", "lr_finite"),
                              reps_full = reps_full, reps_solve = reps_solve,
                              reps_full_finite = reps_full_finite, reps_solve_finite = reps_solve_finite,
                              gap_reps = gap_reps, two_gap_reps = two_gap_reps,
                              grid_n = 0L, gap_grid_n = 21L, max_nodes = 4000L, time_limit = Inf,
                              seed = 770000L, gap_seed = 880000L),
              laws = laws_df, law_p = setNames(lapply(all_laws[!vapply(all_laws, function(l) is.null(l$p), logical(1))],
                                                    `[[`, "p"), vapply(all_laws[!vapply(all_laws, function(l) is.null(l$p), logical(1))], `[[`, "", "name")),
              law_p_rare_by_n = setNames(lapply(ns, function(nn) uc_sim_rare_law(nn)), as.character(ns)),
              summary = summaries, solved = solved, gapcheck = gapcheck,
              seconds = proc.time()[["elapsed"]] - t0, provenance = .sim_manifest())
  dir.create(dirname(cache), showWarnings = FALSE, recursive = TRUE)
  saveRDS(res, cache)
  options(width = 250)
  print(summaries, row.names = FALSE)
  invisible(res)
}

if (sys.nframe() == 0L) uc_sim_all()
