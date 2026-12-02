# Closed-form necessary conditions ("fast certificates") for UC membership.

# Lightweight validation for length-8 probability distributions passed to closed-form checks.
.uc_validate_p <- function(p) {
  if (inherits(p, "bigq")) {
    if (length(p) != 8L || any(is.na(p)) || any(p < 0) || sum(p) != 1) {
      stop("p must be a valid length-8 probability distribution summing to 1.", call. = FALSE)
    }
    return(as.numeric(p))
  }
  if (!is.numeric(p)) {
    stop("p must be a numeric length-8 probability distribution.", call. = FALSE)
  }
  if (length(p) != 8L) {
    stop(sprintf("p must have length 8 (got %d).", length(p)), call. = FALSE)
  }
  if (any(!is.finite(p))) {
    stop("p must contain only finite values (no NA, NaN, or Inf).", call. = FALSE)
  }
  if (any(p < -1e-12)) {
    stop("p entries must be non-negative.", call. = FALSE)
  }
  if (abs(sum(p) - 1) > 1e-9) {
    stop(sprintf("p must sum to 1 (got %.12g).", sum(p)), call. = FALSE)
  }
  as.numeric(p)
}

#' Evans (2012) Theorem 4.2 compatibility check
#'
#' Closed-form check of the necessary condition of Evans (2012, Theorem 4.2)
#' for the UC graph, and the resulting intervals for \eqn{P(Y(x) = 0)}.
#'
#' For each \eqn{\xi \in \{0, 1\}}, the condition requires an interval of
#' values \eqn{b = P(Y(\xi) = 0)} compatible with the four cells
#' \eqn{p(\xi, y, z)}: \eqn{b} must lie between \eqn{P(X = \xi, Y = 0)} and
#' \eqn{1 - P(X = \xi, Y = 1)} and between the roots of two quadratics. The
#' condition is equivalent to the 8 cuts of orbit 1 of [uc_build_cuts()]. It
#' is necessary for UC membership but not sufficient.
#'
#' @param p Length-8 distribution in canonical order (see [uc_dist()]).
#' @param tol Floating-point tolerance on the interval and discriminant tests.
#' @return A list with `ok` (`TRUE` if the condition holds for both
#'   \eqn{\xi = 0, 1}), and `x0`, `x1`: `NULL` if the condition fails for that
#'   \eqn{\xi}, otherwise a list with `b_lo`, `b_hi` (the feasible interval
#'   for \eqn{P(Y(\xi) = 0)}) and `p00`, `p01`, `p10`, `p11`, the cells
#'   \eqn{p(\xi, y, z)} indexed by \eqn{yz}.
#' @references
#' Evans, R. J. (2012). Graphical methods for inequality constraints in
#' marginalized DAGs. *IEEE International Workshop on Machine Learning for
#' Signal Processing*. \doi{10.48550/arXiv.1209.2978}
#' @seealso [uc_evans_ate_bounds()], [uc_membership_check()] with
#'   `mode = "evans_only"`
#' @examples
#' # anti_40_50 passes Evans 4.2 but is not in the UC model
#' p <- uc_dist(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
#' uc_evans_bounds(p)$ok
#' # this one fails Evans 4.2
#' uc_evans_bounds(uc_dist(0, 0, 0.80, 0.10, 0.05, 0.05, 0, 0))$ok
#' @export
uc_evans_bounds <- function(p, tol = 1e-12) {
  p <- .uc_validate_p(p)
  ev_xi <- function(xi) {
    p00 <- p[uc_idx(xi, 0L, 0L)]
    p01 <- p[uc_idx(xi, 0L, 1L)]
    p10 <- p[uc_idx(xi, 1L, 0L)]
    p11 <- p[uc_idx(xi, 1L, 1L)]
    lo <- p00 + p01
    hi <- 1 - p10 - p11
    if (lo > hi + tol) return(NULL)
    d1 <- (1 + p00 - p11)^2 - 4 * p00
    d2 <- (1 + p01 - p10)^2 - 4 * p01
    if (d1 < -tol || d2 < -tol) return(NULL)
    d1 <- max(0, d1); d2 <- max(0, d2)
    lo <- max(lo, ((1 + p00 - p11) - sqrt(d1)) / 2, ((1 + p01 - p10) - sqrt(d2)) / 2)
    hi <- min(hi, ((1 + p00 - p11) + sqrt(d1)) / 2, ((1 + p01 - p10) + sqrt(d2)) / 2)
    if (lo > hi + tol) return(NULL)
    lo <- max(0, min(1, lo)); hi <- max(lo, min(1, hi))
    list(b_lo = lo, b_hi = hi, p00 = p00, p01 = p01, p10 = p10, p11 = p11)
  }
  e0 <- ev_xi(0L)
  e1 <- ev_xi(1L)
  list(ok = (!is.null(e0) && !is.null(e1)), x0 = e0, x1 = e1)
}

#' Closed-form polynomial inequality from orbits 1 and 7
#'
#' Checks the polynomial inequality `uc_k159_poly` (proved in Lean), a
#' necessary condition for UC membership obtained by eliminating all latent
#' parameters from a 5-cut subsystem of orbits 1 and 7. It refutes some
#' distributions that pass Evans 4.2.
#'
#' Let \eqn{U_{141} = p_{000} + p_{010} + p_{100} + p_{111}} and
#' \eqn{U_{143} = p_{000} + p_{001} + p_{100} + p_{111}}. In the regime
#' \eqn{p_{101} > 1/2}, \eqn{p_{110} > 0},
#' \eqn{U_{141}(1 - p_{101}) < p_{101} p_{110}} and
#' \eqn{U_{143}(1 - p_{101}) < p_{101} p_{110}}, membership requires
#' \eqn{p_{000} p_{110} \le U_{141} U_{143}}. The check is applied to all 16
#' images of `p` under [uc_symmetries()]. The comparisons use `tol`, so a
#' failure is a floating-point (not exact) certificate.
#'
#' @inheritParams uc_evans_bounds
#' @return A list with `ok` (`FALSE` if some symmetric image violates the
#'   inequality) and `symmetry` (the label of the first violating image, or
#'   `NULL`).
#' @seealso [uc_antidiag_cross_ratio_check()], [uc_certificate_allowed()]
#' @examples
#' p_k159 <- uc_dist(1/50, 0, 0, 1/40, 0, 3/5, 71/200, 0)
#' uc_evans_bounds(p_k159)$ok   # passes Evans 4.2 ...
#' uc_k159_poly_check(p_k159)   # ... but is refuted here
#' @export
uc_k159_poly_check <- function(p, tol = 1e-12) {
  p <- .uc_validate_p(p)
  check_one <- function(q) {
    p000 <- q[uc_idx(0L, 0L, 0L)]; p100 <- q[uc_idx(1L, 0L, 0L)]
    p010 <- q[uc_idx(0L, 1L, 0L)]; p110 <- q[uc_idx(1L, 1L, 0L)]
    p001 <- q[uc_idx(0L, 0L, 1L)]; p101 <- q[uc_idx(1L, 0L, 1L)]
    p111 <- q[uc_idx(1L, 1L, 1L)]
    U141 <- p000 + p010 + p100 + p111
    U143 <- p000 + p001 + p100 + p111
    if (p101 > 0.5 + tol && p110 > tol &&
        U141 * (1 - p101) < p101 * p110 - tol &&
        U143 * (1 - p101) < p101 * p110 - tol) {
      if (p000 * p110 > U141 * U143 + tol) return(FALSE)
    }
    TRUE
  }
  for (g in uc_symmetries()) {
    if (!check_one(p[order(g$pp)])) return(list(ok = FALSE, symmetry = g$label))
  }
  list(ok = TRUE, symmetry = NULL)
}

#' Cross-ratio law on the anti-diagonal faces
#'
#' On a face of the simplex where the four "diagonal" cells
#' \eqn{p_{000}, p_{100}, p_{011}, p_{111}} are zero and the four anti-diagonal
#' cells \eqn{a = p_{010}}, \eqn{b = p_{001}}, \eqn{c = p_{110}},
#' \eqn{d = p_{101}} are positive, every UC distribution satisfies
#' \eqn{ab = cd} (Lean: `antidiag_face_cross_ratio`). The check is applied to
#' all 16 images of `p` under [uc_symmetries()].
#'
#' The law is derived from the full bilinear model, not from a subset of the
#' cuts, so it is used as a certificate only in full mode
#' ([uc_certificate_allowed()]). A distribution is treated as lying on the face
#' when the diagonal mass is at most `tol`, and as violating the law when
#' \eqn{|ab - cd| >} `tol`.
#'
#' @inheritParams uc_evans_bounds
#' @return A list with `ok` and `symmetry`, as for [uc_k159_poly_check()].
#' @seealso [uc_k159_poly_check()]
#' @examples
#' uc_antidiag_cross_ratio_check(uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0))$ok
#' uc_antidiag_cross_ratio_check(uc_dist(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0))$ok
#' @export
uc_antidiag_cross_ratio_check <- function(p, tol = 1e-10) {
  p <- .uc_validate_p(p)
  check_one <- function(q) {
    diag_sum <- q[uc_idx(0L,0L,0L)] + q[uc_idx(1L,0L,0L)] + q[uc_idx(0L,1L,1L)] + q[uc_idx(1L,1L,1L)]
    a <- q[uc_idx(0L,1L,0L)]; b <- q[uc_idx(0L,0L,1L)]
    c <- q[uc_idx(1L,1L,0L)]; d <- q[uc_idx(1L,0L,1L)]
    if (diag_sum <= tol && a > tol && b > tol && c > tol && d > tol) {
      if (abs(a * b - c * d) > tol) return(FALSE)
    }
    TRUE
  }
  for (g in uc_symmetries()) {
    if (!check_one(p[order(g$pp)])) return(list(ok = FALSE, symmetry = g$label))
  }
  list(ok = TRUE, symmetry = NULL)
}

#' Whether a fast certificate is valid for a constraint set
#'
#' The closed-form checks are consequences of particular cuts. When deciding a
#' relaxation (a subset of the 204 cuts), a closed-form check may only be used
#' to refute \eqn{p} if the cuts it relies on are present.
#'
#' Evans 4.2 is exactly the 8 orbit-1 cuts; `uc_k159_poly` uses cuts from
#' orbits 1 and 7 and their symmetric images; the cross-ratio law is proved
#' from the full bilinear model, so it is valid in full mode only. In full
#' mode every certificate is allowed.
#'
#' @param cert One of `"evans"`, `"k159"`, `"cross_ratio"`.
#' @param mode `"full"` (the UC model) or `"relaxation"`.
#' @param cut_rows Rows of [uc_build_cuts()] in the relaxation; ignored in
#'   full mode.
#' @return `TRUE` or `FALSE`. An error is raised for an unknown `cert`.
#' @seealso [uc_certify()], [uc_membership_check()]
#' @examples
#' cuts <- uc_build_cuts()
#' uc_certificate_allowed("k159", "relaxation", cuts$rows_decoupled_104)
#' uc_certificate_allowed("cross_ratio", "relaxation", cuts$rows_relaxation_126)
#' @export
uc_certificate_allowed <- function(cert, mode = c("full", "relaxation"), cut_rows = NULL) {
  mode <- match.arg(mode)
  if (mode == "full") return(TRUE)
  cuts <- uc_build_cuts()
  switch(cert,
         evans = all(cuts$rows_evans %in% cut_rows),
         k159 = all(c(cuts$rows_evans, cuts$rows_orbit7) %in% cut_rows),
         cross_ratio = FALSE,
         stop("unknown certificate: ", cert))
}

# Gated fast certificates. Returns NULL, or list(certificate, stage) when p is refuted.
.uc_fast_certificates <- function(p, kind, rows, pure = FALSE) {
  if (uc_certificate_allowed("evans", kind, rows) && !uc_evans_bounds(p)$ok) {
    return(list(certificate = "evans", stage = "evans_4.2"))
  }
  if (pure) return(NULL)
  if (uc_certificate_allowed("cross_ratio", kind, rows)) {
    cr <- uc_antidiag_cross_ratio_check(p)
    if (!cr$ok) return(list(certificate = "cross_ratio", stage = paste0("antidiag_cross_ratio:", cr$symmetry)))
  }
  if (uc_certificate_allowed("k159", kind, rows)) {
    k159 <- uc_k159_poly_check(p)
    if (!k159$ok) return(list(certificate = "k159", stage = paste0("uc_k159_poly:", k159$symmetry)))
  }
  NULL
}
