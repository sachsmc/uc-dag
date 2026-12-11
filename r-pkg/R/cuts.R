# The 204 Hall cut facets and their 24 symmetry orbits.

#' The 204 cut inequalities of the binary UC model
#'
#' Enumerates, in exact rational arithmetic, the facets of the transport
#' polytope that involve both \eqn{p} and the response-type table \eqn{M}, and
#' groups them into symmetry orbits.
#'
#' A distribution \eqn{p} is in the UC model if and only if there are
#' response-type distributions \eqn{\alpha} (for \eqn{Z}) and \eqn{\beta}
#' (for \eqn{Y}) such that, for every cut \eqn{k},
#' \deqn{\sum_{i,j} M_{k,\,i + 4(j-1)}\, \alpha_i \beta_j \le \sum_c P_{k,c}\, p_c .}
#' The cuts are the Hall (max-flow/min-cut) conditions for transporting
#' \eqn{\alpha \beta^\top} onto \eqn{p}: of the 256 conditions, one per pair of
#' subsets \eqn{(E_0, E_1)} of \eqn{\{0,1\}^2} (the sets of observed
#' \eqn{(y, z)} cells tested at \eqn{x = 0} and \eqn{x = 1}; unrelated to the
#' latent \eqn{U_1, U_2}), 32 are trivial, 204 are facets
#' and 20 are redundant. In each redundant cut one side is an entire arm
#' (\eqn{x = 0} or \eqn{x = 1}); in complement form the cut is a sum of Evans
#' single-cell bounds. The 204 facets fall into 24 orbits (`orbit`) under the
#' global relabeling group [uc_symmetries()] and 12 classes (`class12`) under
#' the order-64 variable-relabeling group [uc_symmetries_full()], each class a
#' union of orbits.
#'
#' Orbit 1 (8 cuts) is exactly Evans's Theorem 4.2 ([uc_evans_bounds()]). The
#' 104 cuts of the nine "decoupled" orbits \{1, 5, 7, 9, 10, 11, 15, 16, 23\}
#' have no \eqn{s t} term in the parameterization of [uc_exact_st_check()]; they
#' form six of the twelve classes, so being decoupled is a property of the
#' class. The 126-cut relaxation adds orbits \{24, 17, 14, 21\}; it is not a
#' union of classes, so it is not closed under the variable-relabeling group.
#'
#' The facet enumeration uses [rcdd::scdd()] and takes under a second; the
#' result is cached for the session.
#'
#' @return A list with
#'   * `P`: `204 x 8` 0/1 matrix of right-hand-side coefficients on \eqn{p};
#'   * `M`: `204 x 16` 0/1 matrix of left-hand-side coefficients on
#'     \eqn{\mathrm{vec}(\alpha \beta^\top)};
#'   * `id`: stable cut identifier `1 + 16 * mask(E0) + mask(E1)`. In each
#'     mask the bit index is `y + 2 * z`. Row numbers keep their original order.
#'   * `orbit_id`, `class_id`: smallest stable cut identifier in the orbit or class.
#'   * `orbit`: orbit label (1 to 24) of each cut under [uc_symmetries()];
#'   * `class12`: class label (1 to 12) of each cut under
#'     [uc_symmetries_full()];
#'   * `D0`: coefficient of \eqn{s t} in each cut;
#'   * `decoupled_orbits`, `relaxation_126_orbits`: orbit labels of the two
#'     standard relaxations;
#'   * `rows_decoupled_104`, `rows_relaxation_126`, `rows_evans`,
#'     `rows_orbit7`, `rows_orbit14`, `rows_orbit24`: row indices of those
#'     cut families, for use as `cut_rows`.
#' @references
#' Evans, R. J. (2012). Graphical methods for inequality constraints in
#' marginalized DAGs. *IEEE International Workshop on Machine Learning for
#' Signal Processing*. \doi{10.48550/arXiv.1209.2978}
#' @seealso [uc_membership_check()] (relaxation modes), [uc_verify_witness()],
#'   [uc_symmetries()], [uc_symmetries_full()]
#' @examples
#' cuts <- uc_build_cuts()
#' dim(cuts$P)
#' table(cuts$orbit)
#' table(cuts$class12)
#' length(cuts$rows_relaxation_126)
#' @export
uc_build_cuts <- function() {
  if (!is.null(.uc_env$cuts_cache)) return(.uc_env$cuts_cache)
  if (!requireNamespace("rcdd", quietly = TRUE)) {
    stop("Package 'rcdd' is required for exact facet enumeration.")
  }
  rf <- .uc_rf_pairs()

  # Transport polytope V-representation (32 extreme points over 8 p-coords + 16 M-coords)
  T_mat <- matrix(0, nrow = 8, ncol = 32)
  S_mat <- matrix(0, nrow = 16, ncol = 32)
  col <- 0L
  for (iz in 1:4) for (iy in 1:4) for (x in 0:1) {
    col <- col + 1L
    z <- if (x == 0L) rf$b0[iz] else rf$b1[iz]
    y <- if (x == 0L) rf$b0[iy] else rf$b1[iy]
    T_mat[uc_idx(x, y, z), col] <- 1
    S_mat[iz + 4L * (iy - 1L), col] <- 1
  }
  H <- rcdd::scdd(rcdd::makeV(rcdd::d2q(t(rbind(T_mat, S_mat)))))
  ineq <- H$output[H$output[, 1] == "0", , drop = FALSE]
  b_vec <- round(rcdd::q2d(ineq[, 2]))
  P_mat <- round(rcdd::q2d(ineq[, 3:10]))
  M_mat <- round(rcdd::q2d(ineq[, 11:26]))
  mixed <- which(apply(P_mat != 0, 1, any) & apply(M_mat != 0, 1, any))

  # Match each facet to canonical binary bipartite cut form (M_k * vec(alpha x beta) <= P_k * p)
  yz_pairs <- expand.grid(y = 0:1, z = 0:1)
  subsets4 <- as.matrix(expand.grid(c(0L, 1L), c(0L, 1L), c(0L, 1L), c(0L, 1L)))
  P_256 <- matrix(0, nrow = 256, ncol = 8)
  M_256 <- matrix(0, nrow = 256, ncol = 16)
  row <- 0L
  for (i0 in 1:16) {
    E0 <- subsets4[i0, ]
    for (i1 in 1:16) {
      E1 <- subsets4[i1, ]; row <- row + 1L
      for (k in which(E0 == 1L)) P_256[row, uc_idx(0L, yz_pairs$y[k], yz_pairs$z[k])] <- 1
      for (k in which(E1 == 1L)) P_256[row, uc_idx(1L, yz_pairs$y[k], yz_pairs$z[k])] <- 1
      for (k0 in which(E0 == 1L)) for (k1 in which(E1 == 1L)) {
        iz <- 1L + yz_pairs$z[k0] + 2L * yz_pairs$z[k1]
        iy <- 1L + yz_pairs$y[k0] + 2L * yz_pairs$y[k1]
        M_256[row, iz + 4L * (iy - 1L)] <- 1
      }
    }
  }

  ids <- integer(length(mixed))
  for (k in seq_along(mixed)) {
    r <- mixed[k]
    for (j in 1:256) {
      dp <- P_256[j, ] - P_mat[r, ]
      dm <- (-M_256[j, ]) - M_mat[r, ]
      if (length(unique(dp)) == 1L && length(unique(dm)) == 1L && (dp[1] + dm[1] == b_vec[r])) {
        ids[k] <- j
        break
      }
    }
  }
  # Freeze the original mapping from documented row numbers to subset pairs.
  # Enumeration order from cdd must not affect API rows or the Lean examples.
  legacy_ids <- c(
    255, 191, 223, 159, 127, 63, 95, 151, 55, 87, 183, 215, 119, 125, 221, 189, 93, 61,
    157, 23, 31, 21, 29, 149, 53, 85, 181, 213, 117, 25, 153, 57, 89, 185, 217, 121,
    115, 211, 179, 83, 51, 147, 27, 19, 123, 219, 187, 91, 59, 155, 146, 26, 18, 178,
    50, 210, 82, 114, 28, 20, 136, 142, 40, 168, 46, 174, 72, 200, 104, 226, 229,
    230, 227, 228, 231, 232, 78, 206, 110, 233, 234, 237, 238, 172, 44, 140, 76,
    204, 108, 235, 236, 79, 47, 111, 143, 207, 175, 239, 240, 166, 38, 134, 70, 198,
    102, 132, 138, 36, 164, 42, 170, 68, 196, 100, 74, 202, 106, 34, 162, 130, 30, 22,
    24, 194, 66, 98, 252, 124, 220, 92, 156, 60, 188, 116, 212, 84, 180, 52, 148, 186,
    58, 154, 90, 218, 122, 150, 54, 182, 86, 214, 118, 103, 199, 167, 71, 39, 135, 109,
    205, 173, 77, 45, 141, 107, 203, 171, 75, 43, 139, 101, 197, 165, 69, 37, 133, 254,
    126, 222, 94, 158, 62, 190, 152, 56, 184, 88, 99, 195, 163, 67, 216, 35, 120, 131,
    248, 105, 201, 169, 73, 41, 137, 192, 224, 128
  )
  if (anyDuplicated(ids) || !setequal(ids, legacy_ids)) {
    stop("Enumerated transport facets differ from the documented set.")
  }
  ids <- as.integer(legacy_ids)
  canon_P <- P_256[ids, , drop = FALSE]
  canon_M <- M_256[ids, , drop = FALSE]

  # Partition into 24 Z_2^3 x Z_2 symmetry orbits
  syms <- uc_symmetries()
  keys <- sapply(seq_len(nrow(canon_P)), function(k) paste(c(canon_P[k, ], canon_M[k, ]), collapse = ","))
  orbit <- integer(nrow(canon_P))
  for (k in seq_len(nrow(canon_P))) {
    if (orbit[k] != 0L) next
    mems <- sort(unique(na.omit(sapply(syms, function(g) {
      match(paste(c(canon_P[k, ][order(g$pp)], canon_M[k, ][order(g$pm)]), collapse = ","), keys)
    }))))
    orbit[mems] <- max(orbit) + 1L
  }

  # Partition into 12 classes under the order-64 variable-relabeling group
  syms_full <- uc_symmetries_full()
  class12 <- integer(nrow(canon_P))
  for (k in seq_len(nrow(canon_P))) {
    if (class12[k] != 0L) next
    mems <- sort(unique(na.omit(sapply(syms_full, function(g) {
      match(paste(c(canon_P[k, ][order(g$pp)], canon_M[k, ][order(g$pm)]), collapse = ","), keys)
    }))))
    class12[mems] <- max(class12) + 1L
  }

  v_st <- c(1, -1, -1, 1)
  D0 <- as.numeric(canon_M %*% as.numeric(outer(v_st, v_st)))
  decoupled_orbits <- c(1L, 5L, 7L, 9L, 10L, 11L, 15L, 16L, 23L)
  sufficient_126_orbits <- c(decoupled_orbits, 24L, 17L, 14L, 21L)

  res <- list(
    P = canon_P,
    M = canon_M,
    id = ids,
    orbit = orbit,
    class12 = class12,
    orbit_id = as.integer(stats::ave(ids, orbit, FUN = min)),
    class_id = as.integer(stats::ave(ids, class12, FUN = min)),
    D0 = D0,
    decoupled_orbits = decoupled_orbits,
    relaxation_126_orbits = sufficient_126_orbits,
    rows_decoupled_104 = which(orbit %in% decoupled_orbits),
    rows_relaxation_126 = which(orbit %in% sufficient_126_orbits),
    rows_evans = which(orbit == 1L),
    rows_orbit7 = which(orbit == 7L),
    rows_orbit14 = which(orbit == 14L),
    rows_orbit24 = which(orbit == 24L)
  )
  .uc_env$cuts_cache <- res
  res
}
