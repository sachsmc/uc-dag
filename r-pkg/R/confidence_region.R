# Confidence regions for the eight cell probabilities, computed from the counts.

.uc_cells <- c("p000", "p100", "p010", "p110", "p001", "p101", "p011", "p111")

# Validate counts (length-8 vector in canonical order, or 2 x 2 x 2 table); returns a named double vector.
.uc_validate_counts <- function(counts) {
  if (!is.numeric(counts)) stop("counts must be numeric.")
  d <- dim(counts)
  if (length(d) > 1L) {
    if (!identical(as.integer(d), c(2L, 2L, 2L))) stop("counts must have length 8 or be a 2 x 2 x 2 table indexed [x, y, z].")
    v <- tolower(names(dimnames(counts)))
    if (identical(sort(v), c("x", "y", "z")) && !identical(v, c("x", "y", "z"))) {
      stop("counts must be a table indexed [x, y, z], in that order.")
    }
    if (any(vapply(dimnames(counts), identical, NA, c("1", "0")))) {
      stop("The levels of each dimension of counts must be in the order 0, 1.")
    }
  } else {
    if (length(counts) != 8L) stop(sprintf("counts must have length 8 (got %d) or be a 2 x 2 x 2 table.", length(counts)))
    v <- names(counts)
    if (!is.null(v) && setequal(v, .uc_cells) && !identical(v, .uc_cells)) {
      stop("counts must be in the order ", paste(.uc_cells, collapse = ", "), ".")
    }
  }
  x <- as.numeric(counts)
  if (any(!is.finite(x))) stop("counts must contain only finite values (no NA, NaN, or Inf).")
  if (any(x < 0)) stop("counts must be non-negative.")
  if (any(abs(x - round(x)) > 1e-8 * pmax(1, x))) stop("counts must be whole numbers, not proportions.")
  x <- round(x)
  if (sum(x) == 0) stop("counts must not all be zero.")
  stats::setNames(x, .uc_cells)
}

# Cut-off for LR = 2 n KL(phat || p) from the stored search results; NA outside the table.
# Between two sample sizes of the table, the larger of their cut-offs is used.
.uc_lr_cutoff <- function(n, level) {
  if (is.null(.uc_env$lr_cutoffs)) {
    .uc_env$lr_cutoffs <- utils::read.csv(system.file("extdata", "uc_lr_cutoffs.csv", package = "ucbinary", mustWork = TRUE))
  }
  tab <- .uc_env$lr_cutoffs
  tab <- tab[abs(tab$level - level) < 1e-9, ]
  if (nrow(tab) == 0L || n < min(tab$n) || n > max(tab$n)) return(NA_real_)
  max(tab$cutoff[tab$n == max(tab$n[tab$n <= n])], tab$cutoff[tab$n == min(tab$n[tab$n >= n])])
}

# Smallest t with inf_lambda exp(-lambda t) G(lambda) <= 1 - level (Guo and Richardson 2021, Theorem 2),
# on the scale n KL. Each lambda in (0, 1] gives a valid t, so a local minimum is only conservative.
.uc_gr_critical <- function(n, level, k = 8L) {
  # Terms with m^2 > 1600 n are below exp(-800) before the polynomial factor.
  m <- 0:min(n, ceiling(sqrt(1600 * n)) + 50)
  lt <- lgamma(n + 1) - m * log(n) - lgamma(n - m + 1) + lchoose(m + k - 2, k - 2)
  t_of <- function(lam) {
    v <- lt + m * log(lam); a <- max(v)
    (a + log(sum(exp(v - a))) - log1p(-level)) / lam
  }
  lam <- seq(0.01, 1, by = 0.01)
  v <- vapply(lam, t_of, 0)
  i <- which.min(v)
  min(v[i], stats::optimize(t_of, c(lam[max(i - 1L, 1L)], lam[min(i + 1L, 100L)]), tol = 1e-9)$objective)
}

# 2 n KL(phat || m); Inf when m is zero in a cell with a positive count.
.uc_lr_stat <- function(counts, m) {
  k <- counts > 0
  if (any(m[k] <= 0)) return(Inf)
  n <- sum(counts)
  2 * sum(counts[k] * log(counts[k] / (n * m[k])))
}

# Range of each cell over the region: 2 n KL(phat || p) is at least the same divergence for the
# two-cell table (cell i, rest), with equality for some p. Bisection; returns the outer end points.
.uc_lr_cell_range <- function(counts, crit) {
  n <- sum(counts); q <- unname(counts) / n
  bisect <- function(q, out) {
    if (length(q) == 0L) return(q)
    h <- ifelse(q < 1, q * log(q) + (1 - q) * log1p(-q), 0)
    h[q == 0] <- 0
    out <- rep(out, length(q)); inn <- q
    for (it in 1:60) {
      mid <- (out + inn) / 2
      o <- 2 * n * (h - q * log(mid) - (1 - q) * log1p(-mid)) > crit
      out[o] <- mid[o]; inn[!o] <- mid[!o]
    }
    out
  }
  lo <- numeric(8); hi <- rep(1, 8)
  lo[q > 0] <- bisect(q[q > 0], 0)
  hi[q < 1] <- bisect(q[q < 1], 1)
  list(lo = lo, hi = hi)
}

#' Confidence region for the eight cell probabilities
#'
#' Turns the counts of a sample of \eqn{(X, Y, Z)} into a region that contains
#' the distribution \eqn{p} they were drawn from with probability at least
#' `level` (see Methods for how far each method guarantees this).
#'
#' The counts must come from a **simple random sample**: \eqn{n} independent
#' draws from one distribution \eqn{p}, so that they are multinomial. The
#' coverage does not hold for clustered, weighted or stratified samples. With
#' positively correlated observations the region is too small.
#'
#' @section Methods:
#' The first three methods use the likelihood region
#' \eqn{\{p : 2 n\, KL(\hat p \,\|\, p) \le c\}}{{p : 2 n KL(phat || p) <= c}},
#' where \eqn{\hat p}{phat} are the observed proportions. They differ in
#' \eqn{c}.
#'
#' * `"lr"` (default): the smallest cut-off found for which the coverage is at
#'   least `level` for every \eqn{p}, plus a small margin; about 15.6 at the
#'   95% level. For a given \eqn{p} the coverage was computed by an exact
#'   summation in floating point, but the least favourable \eqn{p} comes from a
#'   **numerical search, not from a proof**. The table covers levels 0.90, 0.95
#'   and 0.99 and a grid of sample sizes from 10 to 100,000. Between two
#'   sample sizes the larger cut-off is used. For other levels or sample sizes
#'   the function uses `"lr_finite"` and says so in a message.
#' * `"lr_chisq"`: the usual chi-square quantile with 7 degrees of freedom,
#'   14.07 at the 95% level. This is correct for a fixed \eqn{p} and large
#'   \eqn{n}, but not uniformly. When most expected counts are near 3 the
#'   region can miss \eqn{p} too often: at the 95% level its coverage falls to
#'   about 92%, however large \eqn{n} is.
#' * `"lr_finite"`: the critical value of Guo and Richardson (2021, Theorem 2).
#'   Its coverage is proved for every \eqn{n} and \eqn{p}. It is conservative:
#'   at the 95% level the cut-off is about 23 for \eqn{n = 20} and about 31 for
#'   large \eqn{n}, where margins are about 1.4 times those of `"lr"`.
#' * `"box"`: a Clopper-Pearson interval for each cell with error
#'   `(1 - level) / 8`. Its coverage is proved for every \eqn{n} and \eqn{p}
#'   (exact binomial intervals and the Bonferroni inequality).
#'
#' All cut-offs and end points are computed in floating point.
#'
#' @param counts Eight non-negative whole numbers in the canonical order
#'   `p000, p100, p010, p110, p001, p101, p011, p111` (\eqn{x} varies fastest),
#'   or a `2 x 2 x 2` table indexed `[x, y, z]`, with the levels of each
#'   variable in the order 0, 1. Proportions are not accepted, because the
#'   region depends on the sample size.
#' @param level Confidence level, a number between 0 and 1.
#' @param method The type of region; see Methods.
#' @return A list of class `"uc_confidence_region"` with
#'   * `counts`, `n`, `phat`: the counts, their sum, and the proportions;
#'   * `level`;
#'   * `method`: the method used, `"lr_finite"` if `"lr"` was requested outside
#'     its table;
#'   * `critical_value`: the cut-off \eqn{c} on the scale
#'     \eqn{2 n\, KL}{2 n KL}, or `NA` for the box;
#'   * `G`, `g`: rows with \eqn{G p \le g} for every \eqn{p} in the region.
#'     Together with \eqn{\sum p = 1} they describe the box exactly. For the
#'     likelihood regions they give the range of each cell, which only encloses
#'     the region.
#' @references
#' Guo, F. R. and Richardson, T. S. (2021). Chernoff-type concentration of
#' empirical probabilities in relative entropy. *IEEE Transactions on
#' Information Theory*, 67, 549--558. \doi{10.1109/TIT.2020.3034539}
#' (\doi{10.48550/arXiv.2003.08614})
#'
#' Clopper, C. J. and Pearson, E. S. (1934). The use of confidence or fiducial
#' limits illustrated in the case of the binomial. *Biometrika*, 26, 404--413.
#' @seealso [uc_dist()] for the order of the cells
#' @examples
#' counts <- c(72, 2, 18, 8, 8, 18, 2, 72)
#' r <- uc_confidence_region(counts)
#' r$critical_value
#' cbind(lower = -r$g[9:16], phat = r$phat, upper = r$g[1:8])
#'
#' # Clopper-Pearson box
#' b <- uc_confidence_region(counts, method = "box")
#' cbind(lower = -b$g[9:16], upper = b$g[1:8])
#' @export
uc_confidence_region <- function(counts, level = 0.95, method = c("lr", "lr_chisq", "lr_finite", "box")) {
  method <- match.arg(method)
  counts <- .uc_validate_counts(counts)
  if (!is.numeric(level) || length(level) != 1L || is.na(level) || level <= 0 || level >= 1) {
    stop("level must be a single number between 0 and 1.")
  }
  n <- sum(counts)
  crit <- NA_real_
  if (method == "lr") {
    crit <- .uc_lr_cutoff(n, level)
    if (is.na(crit)) {
      message(sprintf("No \"lr\" cut-off is stored for n = %s and level = %s; using method = \"lr_finite\".",
                      format(n, scientific = FALSE), format(level)))
      method <- "lr_finite"
    }
  }
  if (method == "lr_chisq") crit <- stats::qchisq(level, 7)
  if (method == "lr_finite") crit <- 2 * .uc_gr_critical(n, level)
  if (method == "box") {
    a <- (1 - level) / 16
    r <- list(lo = ifelse(counts == 0, 0, stats::qbeta(a, counts, n - counts + 1)),
              hi = ifelse(counts == n, 1, stats::qbeta(a, counts + 1, n - counts, lower.tail = FALSE)))
  } else {
    r <- .uc_lr_cell_range(counts, crit)
  }
  G <- rbind(diag(8), -diag(8))
  colnames(G) <- .uc_cells
  structure(list(counts = counts, n = n, phat = counts / n, level = level, method = method,
                 critical_value = crit, G = G, g = unname(c(r$hi, -r$lo))),
            class = "uc_confidence_region")
}

# Is the law m in the region? `tol` is added to the cut-off, or to g for the box.
.uc_region_contains <- function(region, m, tol = 0) {
  if (region$method == "box") return(all(region$G %*% m <= region$g + tol))
  .uc_lr_stat(region$counts, m) <= region$critical_value + tol
}

# A row (G, g) with G p <= g for every p in the region and G m > g, for a law m outside it.
# Box: the most violated row. Likelihood region: the tangent plane where the segment from phat to
# m leaves the region. LR is convex, so the plane at any point m0 is valid; m0 is kept on the outer
# side, LR(m0) >= critical value, so that it also cuts off m.
.uc_region_tangent <- function(region, m) {
  m <- pmax(0, as.numeric(m))
  if (.uc_region_contains(region, m)) stop("m is inside the region.")
  if (region$method == "box") {
    i <- which.max(region$G %*% m - region$g)
    return(list(G = region$G[i, , drop = FALSE], g = region$g[i]))
  }
  x <- region$counts; n <- region$n; ph <- region$phat; crit <- region$critical_value
  k <- x > 0
  at <- function(u) m + u * (ph - m)
  # u = 0 is m, u = 1 is phat. Halve to a point outside, then Newton steps: LR is convex and
  # decreasing in u, so they stay outside.
  u <- 0.5
  while (u > 1e-60 && .uc_lr_stat(x, at(u)) < crit) u <- u / 2
  if (u <= 1e-60) u <- 0
  m0 <- at(u); f0 <- .uc_lr_stat(x, m0)
  for (it in 1:50) {
    slope <- -2 * sum(x[k] * (ph[k] - m[k]) / m0[k])
    if (!is.finite(slope) || slope >= 0) break
    u1 <- u + (crit - f0) / slope
    if (u1 <= u) break
    m1 <- at(u1); f1 <- .uc_lr_stat(x, m1)
    if (f1 < crit) break
    u <- u1; m0 <- m1; f0 <- f1
  }
  a <- numeric(8)
  a[k] <- -2 * x[k] / m0[k]
  s <- max(abs(a))
  list(G = matrix(a / s, 1L, dimnames = list(NULL, .uc_cells)), g = (crit - f0 - 2 * n) / s)
}
