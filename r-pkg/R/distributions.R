# Distributions on {0,1}^3, response types, and the symmetry group.

#' Index of a cell of the binary cube
#'
#' Position of \eqn{P(X = x, Y = y, Z = z)} in the canonical length-8
#' distribution vector.
#'
#' The canonical order is `p000, p100, p010, p110, p001, p101, p011, p111`
#' (\eqn{x} varies fastest), so the index is \eqn{1 + x + 2y + 4z}.
#'
#' @param x,y,z Values in \{0, 1\}; vectors are recycled.
#' @return Integer vector of indices in `1:8`.
#' @seealso [uc_dist()]
#' @examples
#' uc_idx(0, 0, 0)
#' uc_idx(1, 0, 1)
#' p <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
#' p[uc_idx(0, 1, 0)]  # P(X = 0, Y = 1, Z = 0)
#' @export
uc_idx <- function(x, y, z) {
  if (!is.numeric(x) || !is.numeric(y) || !is.numeric(z) ||
      any(is.na(x) | (x != 0L & x != 1L)) ||
      any(is.na(y) | (y != 0L & y != 1L)) ||
      any(is.na(z) | (z != 0L & z != 1L))) {
    stop("x, y, and z must be numeric/integer values in {0, 1}.")
  }
  1L + as.integer(x) + 2L * as.integer(y) + 4L * as.integer(z)
}

# Validate a length-8 probability distribution (numeric or gmp::bigq).
# Returns a cleaned numeric length-8 vector (clipped at 0 and renormalized to sum to 1).
.uc_validate_p <- function(p, neg_tol = 1e-12, sum_tol = 1e-9) {
  if (inherits(p, "bigq")) {
    if (length(p) != 8L || any(is.na(p)) || any(p < 0) || sum(p) != 1) {
      stop("p must be a valid length-8 rational probability distribution summing to 1.")
    }
    return(as.numeric(p))
  }
  if (!is.numeric(p)) {
    stop("p must be a numeric (or gmp::bigq) length-8 probability distribution.")
  }
  p <- as.numeric(p)
  if (length(p) != 8L) {
    stop(sprintf("p must have length 8 (got %d).", length(p)))
  }
  if (any(!is.finite(p))) {
    stop("p must contain only finite values (no NA, NaN, or Inf).")
  }
  if (any(p < -neg_tol)) {
    stop("p must be non-negative (entries must be >= 0).")
  }
  if (abs(sum(p) - 1) > sum_tol) {
    stop(sprintf("p must sum to 1 (got %.12g).", sum(p)))
  }
  p <- pmax(0, p)
  p / sum(p)
}

#' Construct a distribution on the binary cube
#'
#' Validates eight cell probabilities and returns them as a named vector in
#' the canonical order used throughout the package.
#'
#' Entries in \eqn{[-}`tol`\eqn{, 0)} are set to zero and the vector is
#' renormalized to sum to one.
#'
#' @param p000,p100,p010,p110,p001,p101,p011,p111 Cell probabilities
#'   \eqn{P(X = x, Y = y, Z = z)}, named `pxyz`.
#' @param tol Tolerance for negative entries and for the sum differing from 1.
#' @return Numeric vector of length 8 in the canonical order (unnamed: the
#'   names are dropped by the clipping step). An error is raised if the
#'   entries are not a probability distribution.
#' @seealso [uc_dist_from_array()], [uc_idx()], [uc_membership_check()]
#' @examples
#' # The anti_45_45 distribution of the vignettes: in the UC model
#' uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
#' @export
uc_dist <- function(p000, p100, p010, p110, p001, p101, p011, p111, tol = 1e-10) {
  p <- c(p000, p100, p010, p110, p001, p101, p011, p111)
  if (!is.numeric(p) || length(p) != 8L || any(!is.finite(p)) || any(p < -tol) || abs(sum(p) - 1) > tol) {
    stop("Invalid probability distribution: entries must be 8 finite numbers >= 0 summing to 1.")
  }
  p <- pmax(0, as.numeric(p))
  p / sum(p)
}

#' Convert a 2 x 2 x 2 array to a distribution vector
#'
#' @param arr A `2 x 2 x 2` array with `arr[x + 1, y + 1, z + 1]` equal to
#'   \eqn{P(X = x, Y = y, Z = z)}.
#' @inheritParams uc_dist
#' @return Numeric vector of length 8 in canonical order, as from [uc_dist()].
#' @seealso [uc_dist()]
#' @examples
#' arr <- array(1 / 8, dim = c(2, 2, 2))
#' uc_dist_from_array(arr)
#' @export
uc_dist_from_array <- function(arr, tol = 1e-10) {
  if (!identical(dim(arr), c(2L, 2L, 2L))) {
    stop("Expected a 2 x 2 x 2 array indexed by [x+1, y+1, z+1].")
  }
  uc_dist(
    arr[1, 1, 1], arr[2, 1, 1], arr[1, 2, 1], arr[2, 2, 1],
    arr[1, 1, 2], arr[2, 1, 2], arr[1, 2, 2], arr[2, 2, 2],
    tol = tol
  )
}

# The four response functions r: {0,1} -> {0,1}, stored at index 1 + r(0) + 2 r(1).
.uc_rf_pairs <- function() {
  data.frame(id = 1:4, b0 = c(0L, 1L, 0L, 1L), b1 = c(0L, 0L, 1L, 1L))
}

#' Symmetries of the binary UC model
#'
#' The 16 relabelings of \eqn{(X, Y, Z)} that map the UC model to itself:
#' flips of \eqn{X}, \eqn{Y} and \eqn{Z} (\eqn{\mathbb{Z}_2^3}) and the swap
#' \eqn{Y \leftrightarrow Z}.
#'
#' Each element acts on distributions through `pp` and on the 16 cells of the
#' response-type table \eqn{M = \alpha \beta^\top} through `pm`; the image of a
#' distribution `p` is `p[order(g$pp)]`. The cut table of [uc_build_cuts()] is
#' partitioned into 24 orbits under this group. The result is cached for the
#' session.
#'
#' @return A list of 16 elements, each a list with
#'   * `pp`: integer permutation of the 8 cells of \eqn{p};
#'   * `pm`: integer permutation of the 16 cells of \eqn{M} (index
#'     \eqn{i + 4(j - 1)} for \eqn{Z}-type \eqn{i} and \eqn{Y}-type \eqn{j});
#'   * `label`: a string `"fx=.,fy=.,fz=.,sw=."` naming the flips and swap.
#' @seealso [uc_build_cuts()]
#' @examples
#' g <- uc_symmetries()
#' length(g)
#' g[[2]]$label
#' p <- uc_dist(0.1, 0.2, 0.05, 0.15, 0.1, 0.1, 0.2, 0.1)
#' p[order(g[[2]]$pp)]
#' @export
uc_symmetries <- function() {
  if (!is.null(.uc_env$sym_perms)) return(.uc_env$sym_perms)
  rf <- .uc_rf_pairs()
  perm_p <- function(fx, fy, fz, swap_yz) {
    pp <- integer(8)
    for (x in 0:1) for (y in 0:1) for (z in 0:1) {
      nx <- if (fx) 1L - x else x
      ny <- if (fy) 1L - y else y
      nz <- if (fz) 1L - z else z
      if (swap_yz) { tmp <- ny; ny <- nz; nz <- tmp }
      pp[uc_idx(x, y, z)] <- uc_idx(nx, ny, nz)
    }
    pp
  }
  perm_rf <- function(fx, flip_val) {
    pr <- integer(4)
    for (i in 1:4) {
      b0 <- rf$b0[i]; b1 <- rf$b1[i]
      if (fx) { tmp <- b0; b0 <- b1; b1 <- tmp }
      if (flip_val) { b0 <- 1L - b0; b1 <- 1L - b1 }
      pr[i] <- 1L + b0 + 2L * b1
    }
    pr
  }
  perm_M <- function(fx, fy, fz, swap_yz) {
    pz <- perm_rf(fx, fz); py <- perm_rf(fx, fy)
    pm <- integer(16)
    for (i in 1:4) for (j in 1:4) {
      ni <- if (swap_yz) py[j] else pz[i]
      nj <- if (swap_yz) pz[i] else py[j]
      pm[i + 4L * (j - 1L)] <- ni + 4L * (nj - 1L)
    }
    pm
  }
  out <- list()
  for (fx in c(FALSE, TRUE)) for (fy in c(FALSE, TRUE)) {
    for (fz in c(FALSE, TRUE)) for (sw in c(FALSE, TRUE)) {
      out[[length(out) + 1L]] <- list(
        pp = perm_p(fx, fy, fz, sw),
        pm = perm_M(fx, fy, fz, sw),
        label = sprintf("fx=%d,fy=%d,fz=%d,sw=%d", fx, fy, fz, sw)
      )
    }
  }
  .uc_env$sym_perms <- out
  out
}

# Draw a length-4 Dirichlet(shape, ..., shape) simplex vector without
# zero-sum underflow at small shape or overflow at huge shape.
.uc_rdirichlet4 <- function(shape) {
  x <- rgamma(4L, shape)
  s <- sum(x)
  if (is.finite(s) && s >= .Machine$double.xmin) return(x / s)
  if (shape < 1) {
    # Exact log-space fallback: Gamma(shape) =d Gamma(shape + 1) * Exp(1)^(-1/shape).
    # Subtract min(e) before dividing by shape so at least one log_g entry is finite
    # even for arbitrarily small positive shape.
    y <- rgamma(4L, shape + 1)
    while (any(!is.finite(y) | y <= 0)) y <- rgamma(4L, shape + 1)
    e <- rexp(4L)
    e <- e - min(e)
    log_g <- log(y) - e / shape
    g <- exp(log_g - max(log_g))
    return(g / sum(g))
  }
  # Huge-shape overflow fallback: Gamma(shape, 1) / shape = 1 + Z / sqrt(shape) + O(1/shape).
  z <- rnorm(4L)
  g <- pmax(0, 1 + z / sqrt(shape))
  s <- sum(g)
  if (!is.finite(s) || s <= 0) return(rep(0.25, 4L))
  g / s
}

#' Sample distributions from the UC model
#'
#' Draws structural models with the UC graph and returns the distributions
#' they induce, together with the true response-type distributions and ATE.
#' Useful as test cases that are members of the model by construction.
#'
#' For each draw, \eqn{\alpha} and \eqn{\beta} are Dirichlet(`alpha_shape`)
#' (small shapes give sparse, near-boundary distributions) and the
#' probabilities \eqn{P(X = 0 \mid R_Z, R_Y)} are independent uniforms.
#'
#' @param n Number of draws.
#' @param alpha_shape Dirichlet concentration for \eqn{\alpha} and \eqn{\beta}.
#' @param seed Optional seed passed to [set.seed()] (this changes the global
#'   random number stream).
#' @return For `n = 1`, a list with `p` (named length-8 distribution),
#'   `alpha`, `beta` (length-4 response-type distributions) and `ate`
#'   (the true ATE, `beta[3] - beta[2]`). For `n > 1`, a list of `n` such lists.
#' @seealso [uc_membership_check()], [uc_ate_bounds()]
#' @examples
#' d <- uc_sample_true(1, seed = 1)
#' d$p
#' d$ate
#' @export
uc_sample_true <- function(n = 1L, alpha_shape = 0.2, seed = NULL) {
  if (!is.numeric(alpha_shape) || length(alpha_shape) != 1L || !is.finite(alpha_shape) || alpha_shape <= 0) {
    stop("alpha_shape must be a single positive finite number.")
  }
  if (!is.null(seed)) set.seed(seed)
  rf <- .uc_rf_pairs()
  draws <- vector("list", n)
  for (k in seq_len(n)) {
    al <- .uc_rdirichlet4(alpha_shape)
    be <- .uc_rdirichlet4(alpha_shape)
    px_mat <- matrix(runif(16), 4, 4)
    p_true <- numeric(8)
    for (rz in 1:4) for (ry in 1:4) {
      m <- al[rz] * be[ry]
      px0 <- px_mat[rz, ry]
      p_true[uc_idx(0L, rf$b0[ry], rf$b0[rz])] <- p_true[uc_idx(0L, rf$b0[ry], rf$b0[rz])] + px0 * m
      p_true[uc_idx(1L, rf$b1[ry], rf$b1[rz])] <- p_true[uc_idx(1L, rf$b1[ry], rf$b1[rz])] + (1 - px0) * m
    }
    names(p_true) <- c("p000", "p100", "p010", "p110", "p001", "p101", "p011", "p111")
    draws[[k]] <- list(p = p_true, alpha = al, beta = be, ate = uc_ate_from_beta(be))
  }
  if (n == 1L) draws[[1L]] else draws
}
