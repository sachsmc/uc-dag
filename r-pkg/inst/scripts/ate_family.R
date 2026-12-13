# ==============================================================================
# ate_family.R — the ATE identified set along a path of laws that starts at p4545
#
# p4545 = (0, 0, 9/20, 1/20, 1/20, 9/20, 0, 0) has two explanations (Lean: p4545_ate_iff).
# In each of them every non-empty pile pours all of its mass into one bin. Pouring w of
# each of the four piles into its other bin gives, in both explanations, the same law
#   p_w = (w, w, 9/20 - w, 1/20 - w, 1/20 - w, 9/20 - w, w, w)   (order p000, p100, ...).
# With u = 100 w, the identified set of p_w is
#   [-(36 + u)/(45 - u), -(4 - u)/(5 - u)]  and  [-u/(5 - u), u/(45 - u)]  for w < 1/60,
#   the single interval [-(36 + u)/(45 - u), u/(45 - u)]                  for w >= 1/60.
# At w = 1/60 a third kind of explanation becomes possible and fills the gap.
#
# For w on a grid in [0, 1/50] this script certifies these sets in rational arithmetic:
#   inner    exact ATE ranges over beta at fixed rational alpha (rcdd::lpcdd). At a fixed
#            alpha the feasible beta form a polytope, so each range is attained in full;
#            the ranges are collected along paths of alpha and must merge into exactly the
#            stated pieces. At w = 1/60 the third explanation is a curve of single points,
#            checked for every point of the curve at once (uc_family_curve_check());
#   outer    rational branch-and-bound exclusions (uc_ate_gap_certify(exact = TRUE)) of
#            every effect more than `margin` outside the pieces;
#   compare  the Manski, Evans and Balke-Pearl intervals.
# For w = 1/100 it also records the four endpoint witnesses with explicit pourings, the
# exclusions at several margins, and the result of uc_ate_bounds(). It writes
# inst/extdata/uc_ate_family.rds, which the "ate-bounds" vignette reads. The run takes
# about fifteen minutes on one core; UC_BENCH_JOBS sets the number of worker processes
# (Unix).
#
# Usage (from r-pkg/, the package root):
#   Rscript inst/scripts/ate_family.R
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

.fq <- function(...) gmp::as.bigq(...)

#' The law p_w for a rational w in [0, 1/20], in the package's cell order.
uc_family_p <- function(w) {
  w <- .fq(w)
  c(w, w, .fq(9, 20) - w, .fq(1, 20) - w, .fq(1, 20) - w, .fq(9, 20) - w, w, w)
}

#' The value of w at which the third explanation becomes possible.
uc_family_threshold <- function() .fq(1, 60)

#' The pieces of the identified set of p_w, each as c(lo, hi).
uc_family_pieces <- function(w) {
  w <- .fq(w); u <- 100 * w
  left_lo <- -(36 + u) / (45 - u); left_hi <- -(4 - u) / (5 - u)
  right_lo <- -u / (5 - u);        right_hi <- u / (45 - u)
  if (w >= uc_family_threshold()) list(c(left_lo, right_hi)) else list(c(left_lo, left_hi), c(right_lo, right_hi))
}

#' Distributions of the Z-types in the package's order (never, 1 - x, x, always). The
#' anchors are the two explanations of p4545; the others attain the endpoints for w < 1/60.
uc_family_alphas <- function(w) {
  w <- .fq(w); h <- .fq(9, 20)
  lm_f <- w / h;  lm_n <- (1 - lm_f) / 2
  lx_i <- 20 * w; lx_n <- (1 - lx_i) / 2
  rm_n <- 2 * w * (1 - 20 * w) / (1 - 40 * w); rm_f <- .fq(1, 10) - 2 * w; rm_i <- 1 - rm_f - 2 * rm_n
  rx_n <- 2 * w * (h - w) / (h - 2 * w);      rx_i <- .fq(9, 10) - 2 * w; rx_f <- 1 - rx_i - 2 * rx_n
  list(left_min = c(lm_n, lm_f, .fq(0), lm_n),
       left_anchor = .fq(c(1, 0, 0, 1), 2),
       left_max = c(lx_n, .fq(0), lx_i, lx_n),
       right_min = c(rm_n, rm_f, rm_i, rm_n),
       right_anchor = .fq(c(0, 1, 9, 0), 10),
       right_max = c(rx_n, rx_f, rx_i, rx_n))
}

#' The third explanation: Z = X except for a share a that is never and a share a that is
#' always 1 (the Y-types are then never, 1 - x and always).
uc_family_third <- function(a) { a <- .fq(a); c(a, .fq(0), 1 - 2 * a, a) }

# The 204 facet cuts with their right-hand sides for the rational law p.
.fam_cuts <- function(p) {
  cuts <- uc_build_cuts()
  rhs <- do.call(c, lapply(seq_len(nrow(cuts$P)), function(k) sum(p[cuts$P[k, ] == 1])))
  list(M = cuts$M, rhs = rhs)
}

.fam_nonneg_rows <- function() t(vapply(1:4, function(j) { v <- rep("0", 6); v[2 + j] <- "1"; v }, character(6)))

#' Exact range of ATE = beta_3 - beta_2 over the beta that satisfy every cut at a fixed
#' alpha (rcdd::lpcdd in rational arithmetic). NULL when no beta is feasible.
uc_family_ate_range <- function(p, alpha, cs = .fam_cuts(p)) {
  rows <- lapply(seq_along(cs$rhs), function(k) {
    g <- .fq(rep(0, 4))
    for (j in 1:4) for (i in 1:4) if (cs$M[k, i + 4 * (j - 1)] == 1) g[j] <- g[j] + alpha[i]
    c("0", as.character(cs$rhs[k]), as.character(-g))
  })
  H <- rbind(do.call(rbind, rows), .fam_nonneg_rows(), c("1", "-1", rep("1", 4)))
  obj <- c("0", "-1", "1", "0")
  lo <- rcdd::lpcdd(H, obj, minimize = TRUE)
  if (lo$solution.type != "Optimal") return(NULL)
  hi <- rcdd::lpcdd(H, obj, minimize = FALSE)
  list(lo = .fq(lo$optimal.value), hi = .fq(hi$optimal.value),
       beta_lo = .fq(lo$primal.solution), beta_hi = .fq(hi$primal.solution))
}

# A vertex of the polytope of the alpha that admit a fixed beta (linear objective obj).
.fam_alpha_vertex <- function(p, beta, obj, minimize, cs) {
  rows <- lapply(seq_along(cs$rhs), function(k) {
    g <- .fq(rep(0, 4))
    for (j in 1:4) for (i in 1:4) if (cs$M[k, i + 4 * (j - 1)] == 1) g[i] <- g[i] + beta[j]
    c("0", as.character(cs$rhs[k]), as.character(-g))
  })
  H <- rbind(do.call(rbind, rows), .fam_nonneg_rows(), c("1", "-1", rep("1", 4)))
  r <- rcdd::lpcdd(H, obj, minimize = minimize)
  if (r$solution.type != "Optimal") return(NULL)
  .fq(r$primal.solution)
}

#' Smallest slack over the 204 cuts of a witness (alpha, beta), in rational arithmetic.
uc_family_min_slack <- function(p, alpha, beta, cs = .fam_cuts(p)) {
  m <- do.call(c, lapply(1:4, function(j) alpha * beta[j]))      # pile (i, j) at i + 4 (j - 1)
  min(do.call(c, lapply(seq_along(cs$rhs), function(k) cs$rhs[k] - sum(m[cs$M[k, ] == 1]))))
}

#' An explicit pouring for a witness: w0 is the mass of each pile (Z-type i, Y-type j, at
#' i + 4 (j - 1)) sent to X = 0, solved in rational arithmetic. `reproduces` recomputes the
#' eight bins from (alpha, beta, w0) and compares them with p exactly.
uc_family_transport <- function(p, alpha, beta) {
  r0 <- function(t) (t - 1) %% 2; r1 <- function(t) (t - 1) %/% 2
  idx <- function(i, j) i + 4 * (j - 1)
  row <- function(flag, rhs, coef) c(flag, as.character(rhs), as.character(-coef))
  H <- NULL
  for (i in 1:4) for (j in 1:4) {
    e <- .fq(rep(0, 16)); e[idx(i, j)] <- 1
    H <- rbind(H, row("0", 0, -e), row("0", alpha[i] * beta[j], e))
  }
  for (cell in 1:8) {
    x <- (cell - 1) %% 2; y <- ((cell - 1) %/% 2) %% 2; z <- (cell - 1) %/% 4
    coef <- .fq(rep(0, 16)); const <- .fq(0)
    for (i in 1:4) for (j in 1:4) {
      zi <- if (x == 0) r0(i) else r1(i); yj <- if (x == 0) r0(j) else r1(j)
      if (zi == z && yj == y) {
        if (x == 0) coef[idx(i, j)] <- 1
        else { coef[idx(i, j)] <- -1; const <- const + alpha[i] * beta[j] }
      }
    }
    H <- rbind(H, row("1", p[cell] - const, coef))
  }
  sol <- rcdd::lpcdd(H, rep("0", 16), minimize = TRUE)
  if (sol$solution.type != "Optimal") return(list(found = FALSE, reproduces = FALSE))
  w0 <- .fq(sol$primal.solution)
  back <- .fq(rep(0, 8))
  for (i in 1:4) for (j in 1:4) {
    c0 <- 1 + 2 * r0(j) + 4 * r0(i); c1 <- 2 + 2 * r1(j) + 4 * r1(i)
    back[c0] <- back[c0] + w0[idx(i, j)]
    back[c1] <- back[c1] + alpha[i] * beta[j] - w0[idx(i, j)]
  }
  list(found = TRUE, reproduces = all(back == p), w0 = as.character(w0))
}

.fam_overlap <- function(r1, r2) !(r1$hi < r2$lo || r2$hi < r1$lo)

# Ranges at midpoints between two alphas until consecutive ranges overlap.
.fam_refine <- function(p, a1, r1, a2, r2, cs, depth) {
  if (is.null(r1) || is.null(r2) || .fam_overlap(r1, r2) || depth == 0L) return(list())
  mid <- (a1 + a2) / 2
  rm <- uc_family_ate_range(p, mid, cs)
  if (is.null(rm)) return(list())
  c(.fam_refine(p, a1, r1, mid, rm, cs, depth - 1L), list(rm), .fam_refine(p, mid, rm, a2, r2, cs, depth - 1L))
}

# Ranges at the vertices of the polytope of alphas that admit beta. Each contains ATE(beta).
.fam_fan <- function(p, beta, cs) {
  out <- list()
  for (i in 1:4) for (mn in c(TRUE, FALSE)) {
    obj <- rep("0", 4); obj[i] <- "1"
    a <- .fam_alpha_vertex(p, beta, obj, mn, cs)
    r <- if (is.null(a)) NULL else uc_family_ate_range(p, a, cs)
    if (!is.null(r)) out[[length(out) + 1L]] <- r
  }
  out
}

# Merge closed intervals list(lo, hi) exactly; returns a list of c(lo, hi).
.fam_union <- function(ranges) {
  los <- do.call(c, lapply(ranges, `[[`, "lo")); his <- do.call(c, lapply(ranges, `[[`, "hi"))
  o <- order(as.numeric(los), as.numeric(his))
  out <- list(); lo <- los[o[1]]; hi <- his[o[1]]
  for (k in o[-1]) {
    if (los[k] <= hi) {
      if (los[k] < lo) lo <- los[k]
      if (his[k] > hi) hi <- his[k]
    } else {
      out[[length(out) + 1L]] <- c(lo, hi); lo <- los[k]; hi <- his[k]
    }
  }
  out[[length(out) + 1L]] <- c(lo, hi)
  out
}

#' At w = 1/60, the pair alpha = (a, 0, 1 - 2a, a), beta = (b, 1 - 2b, 0, b) with ab = 1/30
#' explains p for every a in [1/15, 1/4]; its effect is 2b - 1 = 1/(15 a) - 1, which runs
#' over [-11/15, 0]. On this curve every pile mass is affine in a and b, so the slack of
#' each cut is c0 + c1 a + c2 / (30 a). The check bounds its minimum over the interval in
#' rational arithmetic (at an end, or at the interior minimum when c1, c2 > 0).
uc_family_curve_check <- function(a_lo = .fq(1, 15), a_hi = .fq(1, 4)) {
  p <- uc_family_p(uc_family_threshold()); cs <- .fam_cuts(p)
  u_a <- .fq(c(0, 0, 1, 0)); v_a <- .fq(c(1, 0, -2, 1))   # alpha_i = u_a[i] + v_a[i] a
  s_b <- .fq(c(0, 1, 0, 0)); t_b <- .fq(c(1, -2, 0, 1))   # beta_j = s_b[j] + t_b[j] b
  ok <- vapply(seq_along(cs$rhs), function(k) {
    c0 <- cs$rhs[k]; c1 <- .fq(0); c2 <- .fq(0)
    for (j in 1:4) for (i in 1:4) if (cs$M[k, i + 4 * (j - 1)] == 1) {
      c0 <- c0 - (u_a[i] * s_b[j] + v_a[i] * t_b[j] / 30)
      c1 <- c1 - v_a[i] * s_b[j]
      c2 <- c2 - u_a[i] * t_b[j]
    }
    f <- function(a) c0 + c1 * a + c2 / (30 * a)
    if (f(a_lo) < 0 || f(a_hi) < 0) return(FALSE)
    if (c1 > 0 && c2 > 0) {
      s2 <- c2 / (30 * c1)                               # square of the minimizer
      if (s2 > a_lo^2 && s2 < a_hi^2 && c0 < 0 && 4 * c1 * c2 / 30 < c0^2) return(FALSE)
    }
    TRUE
  }, logical(1))
  a <- .fq(2, 15); al <- uc_family_third(a); be <- c(1 / (30 * a), 1 - 2 / (30 * a), .fq(0), 1 / (30 * a))
  tr <- uc_family_transport(p, al, be)
  list(ok = all(ok), a_range = c(as.character(a_lo), as.character(a_hi)),
       image = c(as.character(1 / (15 * a_hi) - 1), as.character(1 / (15 * a_lo) - 1)),
       example = list(alpha = as.character(al), beta = as.character(be), ate = as.character(be[3] - be[2]),
                      pouring_reproduces_p = tr$reproduces))
}

# Exact ranges along paths of alpha whose union must be exactly the stated pieces.
.fam_inner <- function(w, p, cs) {
  al <- uc_family_alphas(w)
  paths <- list(al[c("left_min", "left_anchor", "left_max")], al[c("right_min", "right_anchor", "right_max")])
  if (w > uc_family_threshold()) paths <- c(paths, list(lapply(10:75, function(k) uc_family_third(.fq(k, 150)))))
  ranges <- list()
  for (path in paths) {
    rs <- lapply(path, function(a) uc_family_ate_range(p, a, cs))
    ranges <- c(ranges, Filter(Negate(is.null), rs))
    for (k in seq_len(length(path) - 1L)) {
      ranges <- c(ranges, .fam_refine(p, path[[k]], rs[[k]], path[[k + 1L]], rs[[k + 1L]], cs, 6L))
    }
  }
  for (nm in c("left_min", "right_min")) {
    r <- uc_family_ate_range(p, al[[nm]], cs); if (!is.null(r)) ranges <- c(ranges, .fam_fan(p, r$beta_lo, cs))
  }
  for (nm in c("left_max", "right_max")) {
    r <- uc_family_ate_range(p, al[[nm]], cs); if (!is.null(r)) ranges <- c(ranges, .fam_fan(p, r$beta_hi, cs))
  }
  curve <- NULL
  if (w == uc_family_threshold()) {
    curve <- uc_family_curve_check()
    if (curve$ok) ranges <- c(ranges, list(list(lo = .fq(curve$image[1]), hi = .fq(curve$image[2]))))
  }
  u <- .fam_union(ranges); claimed <- uc_family_pieces(w)
  ok <- length(u) == length(claimed) &&
    all(mapply(function(a, b) a[1] == b[1] && a[2] == b[2], u, claimed))
  list(ok = ok, n_ranges = length(ranges),
       union = vapply(u, function(x) paste(as.character(x), collapse = " .. "), ""), curve = curve)
}

# Rational exclusions of everything more than `margin` outside the pieces.
.fam_exclude <- function(p, pieces, margin, max_nodes, time_limit) {
  ends <- c(.fq(-1), do.call(c, pieces), .fq(1))
  parts <- list()
  for (k in seq_len(length(pieces) + 1L)) {
    lo <- ends[2 * k - 1L] + if (k > 1L) margin else 0
    hi <- ends[2 * k] - if (k <= length(pieces)) margin else 0
    if (lo < hi) parts[[length(parts) + 1L]] <- c(lo, hi)
  }
  do.call(rbind, lapply(seq_along(parts), function(k) {
    t0 <- proc.time()[["elapsed"]]
    g <- uc_ate_gap_certify(p, parts[[k]][1], parts[[k]][2], exact = TRUE,
                            max_nodes = max_nodes, time_limit = time_limit)
    data.frame(part = k, lo = as.character(parts[[k]][1]), hi = as.character(parts[[k]][2]),
               margin = as.numeric(margin), status = g$status, evidence = g$evidence,
               nodes = g$certify$budget$nodes, seconds = proc.time()[["elapsed"]] - t0)
  }))
}

#' Inner and outer certificates and the comparison bounds for one w.
uc_family_row <- function(w, margin = .fq(1, 10^6), max_nodes = 300000L, time_limit = 1200) {
  w <- .fq(w); p <- uc_family_p(w); cs <- .fam_cuts(p)
  pieces <- uc_family_pieces(w)
  inner <- .fam_inner(w, p, cs)
  ex <- .fam_exclude(p, pieces, margin, max_nodes, time_limit)
  pd <- as.numeric(p)
  ev <- uc_evans_ate_bounds(pd); ma <- uc_manski_ate_bounds(pd)
  bp <- uc_balke_pearl_bounds(pd); iv <- uc_pearl_iv_check(pd)
  num <- function(k, j) if (length(pieces) >= k) as.numeric(pieces[[k]][j]) else NA_real_
  row <- data.frame(w = as.numeric(w), w_exact = as.character(w), n_pieces = length(pieces),
                    lo1 = num(1, 1), hi1 = num(1, 2), lo2 = num(2, 1), hi2 = num(2, 2),
                    pieces_exact = paste(vapply(pieces, function(x) paste(as.character(x), collapse = " .. "), ""),
                                         collapse = " ; "),
                    inner_ok = inner$ok, n_ranges = inner$n_ranges,
                    excluded = all(ex$status == "gap"), exclusion_nodes = sum(ex$nodes),
                    exclusion_seconds = sum(ex$seconds),
                    evans_lo = ev$ate_lo, evans_hi = ev$ate_hi, manski_lo = ma$ate_lo, manski_hi = ma$ate_hi,
                    iv_ok = iv$ok, bp_lo = bp$ate_lo, bp_hi = bp$ate_hi)
  list(row = row, exclusions = cbind(w = as.numeric(w), ex), union = inner$union, curve = inner$curve)
}

#' The example w = 1/100: endpoint witnesses, exclusions at several margins, uc_ate_bounds().
uc_family_example <- function(w = .fq(1, 100), margins = .fq(1, 10^c(3, 4, 6, 8)),
                              grid_n = 41L, max_nodes = 500000L, time_limit = 1800) {
  w <- .fq(w); p <- uc_family_p(w); cs <- .fam_cuts(p); al <- uc_family_alphas(w)
  pieces <- uc_family_pieces(w)
  targets <- list(left_lo = pieces[[1]][1], left_hi = pieces[[1]][2],
                  right_lo = pieces[[2]][1], right_hi = pieces[[2]][2])
  spec <- list(left_lo = c("left_min", "lo"), left_hi = c("left_max", "hi"),
               right_lo = c("right_min", "lo"), right_hi = c("right_max", "hi"))
  witnesses <- do.call(rbind, lapply(names(spec), function(nm) {
    a <- al[[spec[[nm]][1]]]; r <- uc_family_ate_range(p, a, cs)
    b <- if (spec[[nm]][2] == "lo") r$beta_lo else r$beta_hi
    tr <- uc_family_transport(p, a, b)
    data.frame(endpoint = nm, ate = as.character(b[3] - b[2]), matches = (b[3] - b[2]) == targets[[nm]],
               alpha = paste(as.character(a), collapse = " "), beta = paste(as.character(b), collapse = " "),
               min_slack = as.character(uc_family_min_slack(p, a, b, cs)),
               pouring_found = tr$found, pouring_reproduces_p = tr$reproduces)
  }))
  exclusions <- do.call(rbind, lapply(seq_along(margins), function(k) {
    .fam_exclude(p, pieces, margins[k], max_nodes, time_limit)
  }))
  t0 <- proc.time()[["elapsed"]]
  b <- uc_ate_bounds(as.numeric(p), grid_n = grid_n)
  bounds <- list(status = b$status, inner = b$inner, outer = b$outer, disconnected = b$disconnected,
                 certified_gaps = b$certified_gaps, rational_gaps = lapply(b$rational_gaps, as.character),
                 grid = b$grid, grid_status = b$grid_status, seconds = proc.time()[["elapsed"]] - t0)
  list(w = as.character(w), p = as.character(p),
       pieces = vapply(pieces, function(x) paste(as.character(x), collapse = " .. "), ""),
       witnesses = witnesses, exclusions = exclusions, bounds = bounds)
}

#' Just below the threshold the gap is still excluded.
uc_family_below_threshold <- function(w = .fq(199, 12000), margin = .fq(1, 10^6),
                                      max_nodes = 500000L, time_limit = 1800) {
  w <- .fq(w); p <- uc_family_p(w); pieces <- uc_family_pieces(w)
  gap <- c(pieces[[1]][2] + margin, pieces[[2]][1] - margin)
  t0 <- proc.time()[["elapsed"]]
  g <- uc_ate_gap_certify(p, gap[1], gap[2], exact = TRUE, max_nodes = max_nodes, time_limit = time_limit)
  list(w = as.character(w), gap = as.character(gap), status = g$status, evidence = g$evidence,
       nodes = g$certify$budget$nodes, seconds = proc.time()[["elapsed"]] - t0)
}

.fam_manifest <- function() {
  script <- "inst/scripts/ate_family.R"
  source <- if (file.exists(script)) {
    tools::md5sum(c(list.files("R", full.names = TRUE), "DESCRIPTION", script))
  } else NULL
  revision <- if (length(source) && nzchar(Sys.which("git"))) {
    out <- system2("git", c("rev-parse", "HEAD"), stdout = TRUE, stderr = FALSE)
    if (length(out) == 1L) out else NA_character_
  } else NA_character_
  # TRUE when the fingerprinted sources differ from the recorded revision.
  dirty <- if (!is.na(revision)) {
    length(system2("git", c("status", "--porcelain", "--", "R", "DESCRIPTION", script),
                   stdout = TRUE, stderr = FALSE)) > 0L
  } else NA
  packages <- c("ucbinary", "gmp", "rcdd", "lpSolve")
  list(created = Sys.time(), revision = revision, dirty = dirty, source_md5 = source,
       r = R.version.string, platform = R.version$platform,
       packages = setNames(vapply(packages, function(p) as.character(packageVersion(p)), ""), packages))
}

.fam_map <- function(x, f) {
  jobs <- as.integer(Sys.getenv("UC_BENCH_JOBS", "1"))
  if (is.na(jobs) || jobs < 1L) stop("UC_BENCH_JOBS must be a positive integer.")
  if (jobs == 1L || .Platform$OS.type == "windows") return(lapply(x, f))
  out <- parallel::mclapply(x, f, mc.cores = jobs, mc.set.seed = FALSE)
  if (any(vapply(out, function(o) is.null(o) || inherits(o, "try-error"), logical(1)))) {
    stop("A worker failed. Rerun with UC_BENCH_JOBS=1.")
  }
  out
}

#' Run everything and write the cache.
uc_family_all <- function(ws = NULL, margin = .fq(1, 10^6),
                          cache = Sys.getenv("UC_FAMILY_CACHE", file.path("inst", "extdata", "uc_ate_family.rds"))) {
  if (is.null(ws)) ws <- c(lapply(0:16, function(k) .fq(k, 800)), list(uc_family_threshold()))
  ws <- ws[order(vapply(ws, as.numeric, 0))]
  stamp <- function(msg) message(sprintf("[%s] %s", format(Sys.time(), "%H:%M:%S"), msg))
  t0 <- proc.time()[["elapsed"]]
  stamp(sprintf("grid of %d values of w ...", length(ws)))
  jobs <- c(lapply(ws, function(w) list(kind = "row", w = w)), list(list(kind = "example"), list(kind = "below")))
  out <- .fam_map(jobs, function(j) switch(j$kind,
                                           row = uc_family_row(j$w, margin = margin),
                                           example = uc_family_example(),
                                           below = uc_family_below_threshold(margin = margin)))
  rows <- out[seq_along(ws)]
  stamp(sprintf("done in %.0f s", proc.time()[["elapsed"]] - t0))
  res <- list(grid = do.call(rbind, lapply(rows, `[[`, "row")),
              exclusions = do.call(rbind, lapply(rows, `[[`, "exclusions")),
              unions = setNames(lapply(rows, `[[`, "union"), vapply(ws, as.character, "")),
              threshold = list(w = as.character(uc_family_threshold()),
                               curve = Filter(Negate(is.null), lapply(rows, `[[`, "curve"))[[1]],
                               below = out[[length(ws) + 2L]]),
              margin = as.character(margin), example = out[[length(ws) + 1L]],
              seconds = proc.time()[["elapsed"]] - t0, provenance = .fam_manifest())
  dir.create(dirname(cache), showWarnings = FALSE, recursive = TRUE)
  saveRDS(res, cache)
  invisible(res)
}

if (sys.nframe() == 0L) uc_family_all()
