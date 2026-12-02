# Closed-form necessary conditions ("fast certificates") for UC membership.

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
#' \eqn{p_{000} p_{110} \le U_{141} U_{143}}. The check is applied to all 64
#' images of `p` under [uc_symmetries_full()]. The comparisons use `tol`, so a
#' failure is a floating-point (not exact) certificate.
#'
#' @inheritParams uc_evans_bounds
#' @return A list with `ok` (`FALSE` if some symmetric image violates the
#'   inequality) and `symmetry` (the label of the first violating image in
#'   [uc_symmetries_full()], or `NULL`).
#' @seealso [uc_antidiag_cross_ratio_check()], [uc_spp_witness_check()],
#'   [uc_certificate_allowed()], [uc_symmetries_full()]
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
  for (g in uc_symmetries_full()) {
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
#' all 64 images of `p` under [uc_symmetries_full()].
#'
#' The law is derived from the full bilinear model, not from a subset of the
#' cuts, so it is used as a certificate only in full mode
#' ([uc_certificate_allowed()]). A distribution is treated as lying on the face
#' when the diagonal mass is at most `tol`, and as violating the law when
#' \eqn{|ab - cd| >} `tol`.
#'
#' @inheritParams uc_evans_bounds
#' @return A list with `ok` and `symmetry`, as for [uc_k159_poly_check()].
#' @seealso [uc_k159_poly_check()], [uc_spp_witness_check()],
#'   [uc_symmetries_full()]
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
  for (g in uc_symmetries_full()) {
    if (!check_one(p[order(g$pp)])) return(list(ok = FALSE, symmetry = g$label))
  }
  list(ok = TRUE, symmetry = NULL)
}

#' Sihag--Patra--Pan (2026) nonlinear witness \eqn{W \ge 0}
#'
#' Checks the closed-form necessary condition \eqn{W \ge 0} of Sihag, Patra,
#' and Pan (2026, Theorem 1) across all 64 symmetric images of `p` under
#' [uc_symmetries_full()].
#'
#' For an image `q` in canonical ucbinary order, write
#' \eqn{s_1 = q_{000}}, \eqn{s_2 = q_{010}}, \eqn{s_3 = q_{001}},
#' \eqn{s_4 = q_{011}}, \eqn{s_5 = q_{100}}, \eqn{s_6 = q_{110}},
#' \eqn{s_7 = q_{101}}, and \eqn{s_8 = q_{111}}. With
#' \eqn{R = 1 - s_5 - s_8}, \eqn{D = \sqrt{R^2 - 4 s_5 s_8}},
#' \eqn{M = \max(s_1, s_4)}, \eqn{m = \min(s_1, s_4)}, and
#' \eqn{G = s_2 + s_3 + s_6}, Theorem 1 proves that every UC distribution
#' satisfies
#' \deqn{W = 2 M (R + D - 2 s_7 - 2 m) + G^2 \ge 0,}
#' and Lemma 1 proves \eqn{R^2 - 4 s_5 s_8 \ge 0}.
#'
#' If \eqn{R^2 - 4 s_5 s_8 < -\mathrm{tol}} on some image (a Lemma 1
#' violation, which cannot occur when Evans 4.2 holds), that image's witness
#' value is `-Inf` and the check returns `ok = FALSE`. Otherwise `value` is the
#' minimum of \eqn{W} over all 64 images, and `p` is refuted when
#' `value < -tol`. Like the other closed-form checks, this is a floating-point
#' (not exact) certificate. Because \eqn{W} is derived from the full UC model
#' rather than a subset of the 204 cuts, [uc_certificate_allowed()] permits it
#' in full mode only.
#'
#' @inheritParams uc_evans_bounds
#' @return A list with
#'   * `ok`: `TRUE` if every symmetric image satisfies Lemma 1 and
#'     \eqn{W \ge -\mathrm{tol}};
#'   * `value`: the minimum of \eqn{W} over the 64 images in
#'     [uc_symmetries_full()] (`-Inf` if Lemma 1 fails on some image);
#'   * `symmetry`: the label of the minimizing (or Lemma-1-violating) image in
#'     [uc_symmetries_full()] when `ok` is `FALSE`, or `NULL` when `ok` is
#'     `TRUE`.
#' @references
#' Sihag, S., Patra, P., and Pan, A. K. (2026). Full characterization of
#' classicality in minimal no-input causal network: A noise-robust witness.
#' \doi{10.48550/arXiv.2612.00261}
#' @seealso [uc_evans_bounds()], [uc_k159_poly_check()],
#'   [uc_antidiag_cross_ratio_check()], [uc_certificate_allowed()],
#'   [uc_symmetries_full()]
#' @examples
#' uc_spp_witness_check(uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0))
#'
#' # A quantum UC non-member passing Evans 4.2 and k159 (theta = 30 deg)
#' th <- 30 * pi / 180
#' p_q30 <- uc_dist(
#'   (1 + sin(2 * th)) / 16, 0.25,
#'   (1 - sin(2 * th)) / 16, 0.25 * sin(th)^2,
#'   (1 - sin(2 * th)) / 16, 0.25 * cos(th)^2,
#'   (1 + sin(2 * th)) / 16, 0.25
#' )
#' uc_evans_bounds(p_q30)$ok
#' uc_spp_witness_check(p_q30)
#' @export
uc_spp_witness_check <- function(p, tol = 1e-12) {
  p <- .uc_validate_p(p)
  i1 <- uc_idx(0L, 0L, 0L); i2 <- uc_idx(0L, 1L, 0L)
  i3 <- uc_idx(0L, 0L, 1L); i4 <- uc_idx(0L, 1L, 1L)
  i5 <- uc_idx(1L, 0L, 0L); i6 <- uc_idx(1L, 1L, 0L)
  i7 <- uc_idx(1L, 0L, 1L); i8 <- uc_idx(1L, 1L, 1L)
  min_w <- Inf
  min_sym <- NULL
  for (g in uc_symmetries_full()) {
    q <- p[order(g$pp)]
    s1 <- q[i1]; s2 <- q[i2]; s3 <- q[i3]; s4 <- q[i4]
    s5 <- q[i5]; s6 <- q[i6]; s7 <- q[i7]; s8 <- q[i8]
    R <- 1 - s5 - s8
    disc <- R^2 - 4 * s5 * s8
    if (disc < -tol) {
      w <- -Inf
    } else {
      D <- sqrt(max(0, disc))
      M <- max(s1, s4)
      m <- min(s1, s4)
      G <- s2 + s3 + s6
      w <- 2 * M * (R + D - 2 * s7 - 2 * m) + G^2
    }
    if (w < min_w) {
      min_w <- w
      min_sym <- g$label
    }
  }
  ok <- is.finite(min_w) && (min_w >= -tol)
  list(ok = ok, value = min_w, symmetry = if (ok) NULL else min_sym)
}

#' Whether a fast certificate is valid for a constraint set
#'
#' The closed-form checks are consequences of particular cuts or of the full
#' model. When deciding a relaxation (a subset of the 204 cuts), a closed-form
#' check may only be used to refute \eqn{p} if the cuts it relies on are present.
#'
#' Evans 4.2 is exactly the 8 orbit-1 cuts; `uc_k159_poly` uses cuts from
#' orbits 1 and 7 and their symmetric images (both orbits are closed under
#' [uc_symmetries_full()]); the cross-ratio law and the Sihag--Patra--Pan
#' witness (`"spp_w"`, [uc_spp_witness_check()]) are proved from the full model,
#' not from a cut subset, so they are valid in full mode only. In full mode
#' every certificate is allowed.
#'
#' @param cert One of `"evans"`, `"k159"`, `"cross_ratio"`, `"spp_w"`.
#' @param mode `"full"` (the UC model) or `"relaxation"`.
#' @param cut_rows Rows of [uc_build_cuts()] in the relaxation; ignored in
#'   full mode.
#' @return `TRUE` or `FALSE`. An error is raised for an unknown `cert`.
#' @seealso [uc_certify()], [uc_membership_check()]
#' @examples
#' cuts <- uc_build_cuts()
#' uc_certificate_allowed("k159", "relaxation", cuts$rows_decoupled_104)
#' uc_certificate_allowed("cross_ratio", "relaxation", cuts$rows_relaxation_126)
#' uc_certificate_allowed("spp_w", "relaxation", cuts$rows_relaxation_126)
#' @export
uc_certificate_allowed <- function(cert, mode = c("full", "relaxation"), cut_rows = NULL) {
  mode <- match.arg(mode)
  if (mode == "full") return(TRUE)
  cuts <- uc_build_cuts()
  switch(cert,
         evans = all(cuts$rows_evans %in% cut_rows),
         k159 = all(c(cuts$rows_evans, cuts$rows_orbit7) %in% cut_rows),
         cross_ratio = FALSE,
         spp_w = FALSE,
         stop("unknown certificate: ", cert))
}

# Gated fast certificates. Returns NULL, or list(certificate, stage) when p is refuted.
.uc_fast_certificates <- function(p, kind, rows, pure = FALSE) {
  if (uc_certificate_allowed("evans", kind, rows) && !uc_evans_bounds(p)$ok) {
    return(list(certificate = "evans", stage = "evans_4.2"))
  }
  if (pure) return(NULL)
  if (uc_certificate_allowed("k159", kind, rows)) {
    k159 <- uc_k159_poly_check(p)
    if (!k159$ok) return(list(certificate = "k159", stage = paste0("uc_k159_poly:", k159$symmetry)))
  }
  if (uc_certificate_allowed("cross_ratio", kind, rows)) {
    cr <- uc_antidiag_cross_ratio_check(p)
    if (!cr$ok) return(list(certificate = "cross_ratio", stage = paste0("antidiag_cross_ratio:", cr$symmetry)))
  }
  if (uc_certificate_allowed("spp_w", kind, rows)) {
    spp <- uc_spp_witness_check(p)
    if (!spp$ok) return(list(certificate = "spp_w", stage = paste0("spp_witness:", spp$symmetry)))
  }
  NULL
}
