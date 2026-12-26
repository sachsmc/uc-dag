# Shared functions of the calibration study (card O2). Run the scripts from this directory with Rscript.
# T(d) = min over UC laws with effect d of LR(p) = 2 n KL(phat || p).
suppressMessages(pkgload::load_all("../../../r-pkg", quiet = TRUE))
cores <- as.integer(Sys.getenv("UC_JOBS", "15"))

.lib <- file.path(tempdir(), "em")
dir.create(.lib, showWarnings = FALSE)
invisible(file.copy("em.c", .lib, overwrite = TRUE))
.so <- file.path(.lib, paste0("em", .Platform$dynlib.ext))
if (system2(file.path(R.home("bin"), "R"), c("CMD", "SHLIB", "-o", .so, file.path(.lib, "em.c")), stdout = FALSE, stderr = FALSE) != 0) {
  stop("em.c did not compile.")
}
em_dll <- dyn.load(.so)

# Upper bound on T(d) by EM. x: 8 x R counts; d: one effect, or one per column; NA leaves the effect free
# (the statistic of the model check). start: 24 x S matrix of (alpha, beta, t(px0)). Local search.
em_T <- function(x, d, start = matrix(0, 24, 0), nr = 6L, maxit = 3000L, tol = 1e-6, stop = 0, par = FALSE) {
  x <- matrix(as.numeric(x), 8L)
  s <- .Call(em_dll$em_T, x, rep_len(as.numeric(d), ncol(x)), start + 0, as.integer(nr), as.integer(maxit), tol, stop)
  if (par) s else s$T
}

# Law from alpha, beta and px0[i, j] = P(X = 0 | Z type i, Y type j).
law_of <- function(al, be, px0) unname(.uc_law_from_types(al, be, outer(al, be) * px0))
par_of <- function(al, be, px0) c(al, be, t(px0))
split_par <- function(t) list(al = t[1:4], be = t[5:8], px0 = matrix(t[9:24], 4L, byrow = TRUE))

# A likelihood region with any cut-off.
region_at <- function(x, crit) {
  r <- suppressMessages(uc_confidence_region(x, method = "lr_chisq"))
  b <- .uc_lr_cell_range(r$counts, crit)
  r$critical_value <- crit
  r$g <- unname(c(b$hi, -b$lo))
  r
}

# Is T(d) > crit? By the package solver: TRUE, FALSE or NA (search not finished).
above <- function(x, d, crit, max_nodes = 4000L) {
  s <- .uc_region_bracket(region_at(x, crit), "upper", ate_range = c(d, d), max_nodes = max_nodes)
  switch(s$status, excluded = TRUE, allowed = FALSE, NA)
}

# T(d) by bisection on the cut-off with the package solver: c(lo, hi, unfinished). lo is a cut-off at which d is
# excluded, hi the LR of a law with effect d (floating point). up: a known upper bound, such as LR(p0).
solver_T <- function(x, d, up, tol = 0.02, max_nodes = 4000L) {
  lo <- 0; hi <- up; undecided <- 0
  while (hi - lo > tol) {
    mid <- if (lo == 0 && hi < 0.1) hi / 2 else (lo + hi) / 2
    s <- .uc_region_bracket(region_at(x, mid), "upper", ate_range = c(d, d), max_nodes = max_nodes)
    if (s$status == "excluded") lo <- mid
    else if (s$status == "allowed") hi <- min(mid, .uc_lr_stat(x, s$witness$law))
    else { undecided <- 1; break }
  }
  c(lo = lo, hi = hi, unfinished = undecided)
}

lr0 <- function(x, p) apply(matrix(x, 8L), 2L, .uc_lr_stat, m = p)
mc <- function(X, f, ...) {
  r <- parallel::mclapply(X, f, ..., mc.cores = cores, mc.preschedule = FALSE)
  bad <- vapply(r, inherits, NA, "try-error")
  if (any(bad)) stop("worker failed: ", r[[which(bad)[1L]]])
  r
}
