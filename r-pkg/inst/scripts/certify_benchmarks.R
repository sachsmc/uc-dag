# ==============================================================================
# certify_benchmarks.R — certified results used by the vignette and the slow tests
#
# Computes, with the certified solver of the ucbinary package:
#   gaps         all Evans-passing set.seed(999) Dirichlet(0.12) draws + anti_40_50 + p_diag
#   slices       the Fig 4.1B (eps = 0.08) and Fig 4.3 grids
#   specificity  certified-UC test sets S1-S5 and heuristic-only rejection rates
#   relaxations  pure cut-family verdicts on the gaps (Fig 4.5B, Section 5.2)
#   anatomy      the Fig 4.4 diagnostic matrix
#   ate          ATE brackets / certified gaps for the Fig 6.2 cases and the draw-3 profile
#   exact        exact-arithmetic certificates for every gap and non-Evans slice non-member
# and writes inst/extdata/uc_benchmarks.rds, which the "characterization" vignette and
# the slow tests read. The full run takes about an hour.
#
# Usage (from r-pkg/, the package root):
#   Rscript inst/scripts/certify_benchmarks.R [component ...]
# This loads the package source with pkgload::load_all() (or the installed ucbinary if
# pkgload is not available). The functions can also be sourced into a session in which
# ucbinary is attached.
# ==============================================================================

if (!exists("uc_certify", mode = "function")) {
  if (file.exists("DESCRIPTION") && requireNamespace("pkgload", quietly = TRUE)) {
    pkgload::load_all(".", quiet = TRUE)
  } else {
    library(ucbinary)
  }
}
# The benchmark tables are double vectors by design. The exact component reads them as the
# rational laws with exactly their binary64 values, so the one-time warning is not needed.
options(ucbinary.warn_exact_double = FALSE)

uc_bench_draws <- function() {
  set.seed(999)
  lapply(1:1000, function(k) { p <- rgamma(8, 0.12); p / sum(p) })
}

uc_bench_named <- function() {
  list(anti_40_50 = c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0),
       p_diag = c(0.113468, 0.030549, 3e-06, 0, 6.3e-05, 6e-06, 0.221597, 0.634314))
}

.bench_map <- function(x, f) {
  jobs <- as.integer(Sys.getenv("UC_BENCH_JOBS", "1"))
  if (is.na(jobs) || jobs < 1L) stop("UC_BENCH_JOBS must be a positive integer.")
  if (jobs == 1L || .Platform$OS.type == "windows") return(lapply(x, f))
  out <- parallel::mclapply(x, f, mc.cores = jobs, mc.set.seed = FALSE)
  if (any(vapply(out, function(x) is.null(x) || inherits(x, "try-error"), logical(1)))) {
    stop("A benchmark worker failed. Rerun the affected component with one worker.")
  }
  out
}

.bench_row <- function(name, r, elapsed) {
  data.frame(name = name, status = r$status, certificate = r$certificate,
             evidence = r$evidence, stage = r$stage,
             distance_lb = if (is.null(r$distance_lb)) NA_real_ else r$distance_lb,
             nodes = if (is.null(r$budget)) 0L else r$budget$nodes,
             seconds = elapsed,
             exact_target = if (is.null(r$exact_target)) NA_character_ else
               paste(as.character(r$exact_target), collapse = ","),
             stringsAsFactors = FALSE)
}

#' Certified classification of every Evans-passing benchmark draw plus the hand-built cases
uc_bench_gaps <- function(verbose = TRUE) {
  draws <- uc_bench_draws()
  ev <- which(vapply(draws, function(p) uc_evans_bounds(p)$ok, logical(1)))
  cand <- c(uc_bench_named(), setNames(draws[ev], paste0("g", ev)))
  out <- do.call(rbind, .bench_map(names(cand), function(nm) {
    start <- proc.time()[["elapsed"]]
    r <- uc_membership_check(cand[[nm]])
    if (verbose && r$status != "member") message(sprintf("  %s: %s (%s)", nm, r$status, r$certificate))
    .bench_row(nm, r, proc.time()[["elapsed"]] - start)
  }))
  attr(out, "n_draws") <- length(draws); attr(out, "n_evans_pass") <- length(ev)
  out
}

uc_bench_slice_41b <- function() {
  xs <- seq(0.01, 0.85, length.out = 23L)
  pts <- expand.grid(i = seq_along(xs), j = seq_along(xs))
  pts$x <- xs[pts$i]; pts$y <- xs[pts$j]
  pts <- pts[0.87 - pts$x - pts$y >= 0, ]
  pts$p <- lapply(seq_len(nrow(pts)), function(k) uc_dist(0.04, 0, pts$x[k], 0.87 - pts$x[k] - pts$y[k], 0.05, pts$y[k], 0, 0.04))
  pts
}

uc_bench_slice_43 <- function() {
  us <- seq(0, 0.05, length.out = 15L)
  pts <- expand.grid(i = seq_along(us), j = seq_along(us))
  pts$x <- us[pts$i]; pts$y <- us[pts$j]
  pts$p <- lapply(seq_len(nrow(pts)), function(k) uc_dist(0.02, 0, pts$x[k], 0.025, pts$y[k], 0.60, 0.355 - pts$x[k] - pts$y[k], 0))
  pts
}

.bench_classify <- function(pts, heuristic_restarts) {
  r <- .bench_map(pts$p, uc_membership_check)
  pts$status <- vapply(r, `[[`, character(1), "status")
  pts$certificate <- vapply(r, function(z) if (is.na(z$certificate)) NA_character_ else z$certificate, character(1))
  pts$evidence <- vapply(r, `[[`, character(1), "evidence")
  pts$stage <- vapply(r, `[[`, character(1), "stage")
  pts$distance_lb <- vapply(r, function(z) if (is.null(z$distance_lb)) NA_real_ else z$distance_lb, numeric(1))
  # the original vignette classification (heuristic search only, no certification)
  pts$heuristic <- unlist(.bench_map(seq_len(nrow(pts)), function(k) {
    if (!is.na(pts$certificate[k]) && pts$certificate[k] %in% c("evans", "k159", "cross_ratio", "spp_w")) return(pts$status[k])
    uc_membership_check(pts$p[[k]], n_restarts = heuristic_restarts, certify = FALSE)$status
  }), use.names = FALSE)
  pts
}

#' Certified classification of the two vignette slices
uc_bench_slices <- function() {
  list(fig41b = .bench_classify(uc_bench_slice_41b(), heuristic_restarts = 6L),
       fig43 = .bench_classify(uc_bench_slice_43(), heuristic_restarts = 22L))
}

.gen_uc <- function(al, be, qx) {
  rf <- ucbinary:::.uc_rf_pairs(); p <- numeric(8)
  for (rz in 1:4) for (ry in 1:4) {
    m <- al[rz] * be[ry]
    p[uc_idx(0, rf$b0[ry], rf$b0[rz])] <- p[uc_idx(0, rf$b0[ry], rf$b0[rz])] + qx[rz, ry] * m
    p[uc_idx(1, rf$b1[ry], rf$b1[rz])] <- p[uc_idx(1, rf$b1[ry], rf$b1[rz])] + (1 - qx[rz, ry]) * m
  }
  p
}

#' Specificity test sets S1-S4 (S5 is taken from the slices)
uc_bench_spec_sets <- function() {
  S1 <- lapply(uc_sample_true(200L, alpha_shape = 0.2, seed = 123), `[[`, "p")
  set.seed(2026)
  S2 <- c(lapply(1:150, function(k) { al <- rgamma(4, 1); be <- rgamma(4, 1)
            .gen_uc(al / sum(al), be / sum(be), matrix(rbinom(16, 1, 0.5), 4)) }),
          lapply(1:150, function(k) { al <- rgamma(4, 0.3); be <- rgamma(4, 0.3)
            .gen_uc(al / sum(al), be / sum(be), matrix(rbinom(16, 1, 0.5), 4)) }))
  set.seed(2027)
  S3 <- lapply(1:100, function(k) {
    al <- rgamma(4, 1) * (runif(4) < 0.6); be <- rgamma(4, 1) * (runif(4) < 0.6)
    if (sum(al) == 0) al[sample(4, 1)] <- 1
    if (sum(be) == 0) be[sample(4, 1)] <- 1
    .gen_uc(al / sum(al), be / sum(be), matrix(rbinom(16, 1, 0.5), 4))
  })
  # S4: near-boundary members, p = (1 - lambda) g + lambda * uniform. The lambda values are the
  # output of the independent bisection recorded in review/independent/reference/boundary_members.csv
  # (a copy ships in inst/extdata/reference/boundary_members.csv); they are hard-coded here so this
  # script stays self-contained rather than reading the reference file at run time.
  lam <- c(anti_40_50 = 0.031372, p_diag = 0.018921, g159 = 0.058044, g189 = 0.005005, g218 = 0.375,
           g247 = 0.002747, g266 = 0.004944, g275 = 0.090637, g300 = 0.002808, g359 = 0.012329,
           g441 = 0.01355, g467 = 0.107605, g511 = 0.5, g515 = 0.025208, g516 = 0.032104, g528 = 0.029053,
           g635 = 0.057739, g664 = 0.125, g705 = 0.109985, g714 = 0.4375, g741 = 0.007812, g795 = 0.3125,
           g855 = 0.032593, g916 = 0.027466, g961 = 0.075928, g976 = 0.01062)
  draws <- uc_bench_draws(); named <- uc_bench_named()
  S4 <- lapply(names(lam), function(nm) {
    g <- if (nm %in% names(named)) named[[nm]] else draws[[as.integer(sub("g", "", nm))]]
    (1 - lam[[nm]]) * g + lam[[nm]] / 8
  })
  names(S4) <- names(lam)
  list(S1 = S1, S2 = S2, S3 = S3, S4 = S4)
}

#' Specificity: certified status and heuristic-only rejection rates on true UC sets
uc_bench_specificity <- function(slices = NULL) {
  sets <- uc_bench_spec_sets()
  if (!is.null(slices)) {
    mem <- function(s) s$p[s$status == "member"]
    sets$S5 <- c(mem(slices$fig41b), mem(slices$fig43))
  }
  res <- lapply(names(sets), function(nm) {
    P <- sets[[nm]]
    cert <- unlist(.bench_map(P, function(p) uc_membership_check(p)$status), use.names = FALSE)
    heur <- function(nr) unlist(.bench_map(P, function(p) {
      uc_membership_check(p, n_restarts = nr, certify = FALSE)$status
    }), use.names = FALSE)
    h6 <- heur(6L); h25 <- heur(25L)
    h200 <- if (nm == "S4") heur(200L) else rep(NA_character_, length(P))
    data.frame(set = nm, n = length(P),
               certified_non_member = sum(cert == "non_member"), certified_unknown = sum(cert == "unknown"),
               certified_member = sum(cert == "member"),
               heuristic_miss_6 = sum(h6 != "member"), heuristic_miss_25 = sum(h25 != "member"),
               heuristic_miss_200 = if (nm == "S4") sum(h200 != "member") else NA_integer_,
               stringsAsFactors = FALSE)
  })
  do.call(rbind, res)
}

uc_bench_families <- function() {
  cuts <- uc_build_cuts()
  list(`Orbit 1 (Evans 4.2)` = cuts$rows_evans,
       `Orbits 1 + 24` = which(cuts$orbit %in% c(1L, 24L)),
       `Orbits 1 + 7` = which(cuts$orbit %in% c(1L, 7L)),
       `9 decoupled orbits (104)` = cuts$rows_decoupled_104,
       `104 + Orbit 24 (106)` = which(cuts$orbit %in% c(cuts$decoupled_orbits, 24L)),
       `126-cut relaxation` = cuts$rows_relaxation_126,
       `All 204 cuts` = seq_len(nrow(cuts$P)))
}

#' Pure cut-family verdicts on the certified gaps
uc_bench_relaxations <- function(gaps) {
  draws <- uc_bench_draws(); named <- uc_bench_named()
  gap_names <- gaps$name[gaps$status == "non_member"]
  getp <- function(nm) if (nm %in% names(named)) named[[nm]] else draws[[as.integer(sub("g", "", nm))]]
  fam <- uc_bench_families()
  # The legacy "All 204 cuts" column stores the full reference pipeline,
  # including its fast checks. The vignette labels it as the reference.
  full_rows <- seq_len(nrow(uc_build_cuts()$P))
  m <- sapply(fam, function(rows) unlist(.bench_map(gap_names, function(nm) {
    if (length(rows) == length(full_rows)) {
      s <- gaps$status[match(nm, gaps$name)]
      return(switch(s, member = "passes", non_member = "fails", "unknown"))
    }
    uc_membership_check(getp(nm), mode = "custom", cut_rows = rows, pure = TRUE)$status
  }), use.names = FALSE))
  rownames(m) <- gap_names
  k159 <- vapply(gap_names, function(nm) if (uc_k159_poly_check(getp(nm))$ok) "passes" else "fails", character(1))
  cbind(`uc_k159_poly` = k159, m)
}

#' Fig 4.4: verdicts of nested families on representative distributions
uc_bench_anatomy <- function() {
  draws <- uc_bench_draws(); named <- uc_bench_named()
  ex <- list(anti_40_50 = named$anti_40_50, p_diag = named$p_diag, g159 = draws[[159]], g976 = draws[[976]],
             g741 = draws[[741]], g300 = draws[[300]], g335 = draws[[335]])
  cuts <- uc_build_cuts()
  st <- t(sapply(ex, function(p) c(
    `Evans 4.2` = if (uc_evans_bounds(p)$ok) "passes" else "fails",
    `uc_k159_poly` = if (uc_k159_poly_check(p)$ok) "passes" else "fails",
    `Decoupled 104` = uc_membership_check(p, mode = "custom", cut_rows = cuts$rows_decoupled_104, pure = TRUE)$status,
    `Relaxation 126` = uc_membership_check(p, mode = "custom", cut_rows = cuts$rows_relaxation_126, pure = TRUE)$status,
    `UC (certified)` = uc_membership_check(p)$status)))
  list(P = do.call(rbind, ex), status = st)
}

#' ATE: certified brackets and gaps for the Fig 6.2 cases, and the draw-3 feasibility profile
uc_bench_ate <- function() {
  td <- uc_sample_true(15L, alpha_shape = 0.3, seed = 7L)
  cases <- list(anti_45_45 = list(p = uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0), true_ate = c(-0.8, 0), grid_n = 21L),
                p_ok = list(p = uc_dist(0.02, 0, 0.04, 0.025, 0.04, 0.60, 0.275, 0), true_ate = NA_real_, grid_n = 11L),
                `UC draw 3` = list(p = td[[3]]$p, true_ate = td[[3]]$ate, grid_n = 11L),
                `UC draw 6` = list(p = td[[6]]$p, true_ate = td[[6]]$ate, grid_n = 11L),
                `UC draw 11` = list(p = td[[11]]$p, true_ate = td[[11]]$ate, grid_n = 11L),
                `UC draw 12` = list(p = td[[12]]$p, true_ate = td[[12]]$ate, grid_n = 11L))
  bounds <- .bench_map(cases, function(cs) c(uc_ate_bounds(cs$p, grid_n = cs$grid_n), list(true_ate = cs$true_ate)))
  p3 <- td[[3]]$p
  ev3 <- uc_evans_ate_bounds(p3)
  ds <- seq(ev3$ate_lo, ev3$ate_hi, length.out = 25L)
  r <- .bench_map(ds, function(d) uc_ate_feasible(p3, d))
  prof <- data.frame(delta = ds, status = vapply(r, `[[`, character(1), "status"),
                     evidence = vapply(r, `[[`, character(1), "evidence"),
                     stage = vapply(r, `[[`, character(1), "stage"))
  list(bounds = bounds, profile3 = prof)
}

#' Exact-arithmetic certificates for the headline non-members: every gap and every slice
#' point refuted by something other than the closed-form Evans check
uc_bench_exact <- function(gaps, slices) {
  draws <- uc_bench_draws(); named <- uc_bench_named()
  getp <- function(nm) if (nm %in% names(named)) named[[nm]] else draws[[as.integer(sub("g", "", nm))]]
  gn <- gaps$name[gaps$status == "non_member"]
  P <- setNames(lapply(gn, getp), gn)
  for (sl in names(slices)) {
    s <- slices[[sl]]
    k <- which(s$status == "non_member" & s$certificate != "evans")
    P[sprintf("%s(%d,%d)", sl, s$i[k], s$j[k])] <- s$p[k]
  }
  do.call(rbind, .bench_map(names(P), function(nm) {
    start <- proc.time()[["elapsed"]]
    r <- uc_membership_check(P[[nm]], exact = TRUE, max_nodes = 50000L)
    .bench_row(nm, r, proc.time()[["elapsed"]] - start)
  }))
}

.bench_manifest <- function() {
  source <- if (file.exists("inst/scripts/certify_benchmarks.R")) {
    files <- c(list.files("R", full.names = TRUE), "DESCRIPTION", "inst/scripts/certify_benchmarks.R")
    tools::md5sum(files)
  } else NULL
  revision <- if (length(source) && nzchar(Sys.which("git"))) {
    out <- system2("git", c("rev-parse", "HEAD"), stdout = TRUE, stderr = FALSE)
    if (length(out) == 1L) out else NA_character_
  } else NA_character_
  # TRUE when the fingerprinted sources differ from the recorded revision.
  dirty <- if (!is.na(revision)) {
    status <- system2("git", c("status", "--porcelain", "--", "R", "DESCRIPTION",
                               "inst/scripts/certify_benchmarks.R"), stdout = TRUE, stderr = FALSE)
    length(status) > 0L
  } else NA
  packages <- c("ucbinary", "lpSolve", "gmp", "rcdd")
  list(revision = revision, dirty = dirty, source_md5 = source, r = R.version.string,
       platform = R.version$platform,
       packages = setNames(vapply(packages, function(p) as.character(packageVersion(p)), ""), packages),
       methods = lapply(c("uc_membership_check", "uc_certify", "uc_ate_feasible", "uc_ate_bounds"), function(nm) {
         list(function_name = nm, defaults = vapply(formals(get(nm)), deparse1, ""))
       }),
       seeds = c(sparse = 999L, true_uc = 123L, deterministic = 2026L, faces = 2027L, ate = 7L))
}

uc_bench_all <- function(components = c("gaps", "slices", "specificity", "relaxations", "anatomy", "ate", "exact"),
                         cache = Sys.getenv("UC_BENCH_CACHE", file.path("inst", "extdata", "uc_benchmarks.rds"))) {
  all_components <- c("gaps", "slices", "specificity", "relaxations", "anatomy", "ate", "exact")
  if (any(!components %in% all_components)) stop("Unknown benchmark component.")
  res <- if (file.exists(cache) && !setequal(components, all_components)) readRDS(cache) else list()
  manifest <- .bench_manifest()
  timing <- if (is.null(res$timing)) list() else res$timing
  provenance <- if (is.null(res$provenance)) list() else res$provenance
  run <- function(nm, expr) {
    message(sprintf("[%s] %s ...", format(Sys.time(), "%H:%M:%S"), nm))
    t0 <- proc.time()[["elapsed"]]; val <- expr
    timing[[nm]] <<- proc.time()[["elapsed"]] - t0
    provenance[[nm]] <<- c(list(created = Sys.time()), manifest)
    message(sprintf("    done in %.0f s", timing[[nm]]))
    val
  }
  if ("gaps" %in% components) res$gaps <- run("gaps", uc_bench_gaps())
  if ("slices" %in% components) res$slices <- run("slices", uc_bench_slices())
  if ("specificity" %in% components) res$specificity <- run("specificity", uc_bench_specificity(res$slices))
  if ("relaxations" %in% components) res$relaxations <- run("relaxations", uc_bench_relaxations(res$gaps))
  if ("anatomy" %in% components) res$anatomy <- run("anatomy", uc_bench_anatomy())
  if ("ate" %in% components) res$ate <- run("ate", uc_bench_ate())
  if ("exact" %in% components) res$exact <- run("exact", uc_bench_exact(res$gaps, res$slices))
  res$timing <- timing
  res$provenance <- provenance
  res$created <- Sys.time()
  dir.create(dirname(cache), showWarnings = FALSE, recursive = TRUE)
  saveRDS(res, cache)
  invisible(res)
}

if (sys.nframe() == 0L) {
  args <- commandArgs(trailingOnly = TRUE)
  if (length(args)) uc_bench_all(args) else uc_bench_all()
}
