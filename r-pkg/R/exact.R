# At fixed alpha or beta, the other type distribution and the splits enter linearly.
.uc_exact_candidate <- function(prob, alpha, beta, side = 0, ate_range = NULL) {
  q <- gmp::as.bigq
  solve_fixed <- function(fixed, fix_alpha) {
    fixed <- q(fixed)
    if (length(fixed) != 4L || anyNA(fixed) || any(fixed < 0) || sum(fixed) == 0) return(NULL)
    fixed <- fixed / sum(fixed)
    product <- q(matrix(0, 16, 4))
    for (i in 1:4) {
      rows <- if (fix_alpha) i * 4L + (-3:0) else seq(i, 16L, by = 4L)
      product[rows, i] <- fixed
    }

    n <- if (prob$mode == "full") 20L else 4L
    eq <- q(matrix(c(rep(1, 4), rep(0, n - 4L)), nrow = 1L))
    rhs_eq <- q(1)
    if (prob$mode == "full") {
      cells <- prob$Aeq[prob$beq_cells, , drop = FALSE]
      eq <- rbind(eq, cbind(gmp::`%*%`(q(cells[, 9:24]), product), q(cells[, 25:40])))
      rhs_eq <- c(rhs_eq, prob$p_exact)
      g <- cbind(-product, q(diag(16L)))
      rhs <- q(numeric(16L))
    } else {
      g <- gmp::`%*%`(q(prob$G0[seq_len(prob$nslack), 9:24, drop = FALSE]), product)
      rhs <- gmp::`%*%`(q(prob$h0_p), prob$p_exact)
    }
    contrast <- q(c(0, -1, 1, rep(0, n - 3L)))
    if (!is.null(ate_range)) {
      if (fix_alpha) {
        g <- rbind(g, contrast, -contrast)
        rhs <- c(rhs, ate_range[2], -ate_range[1])
      } else {
        effect <- fixed[3] - fixed[2]
        if (effect < ate_range[1] || effect > ate_range[2]) return(NULL)
      }
    }
    g <- rbind(g, q(-diag(n)))
    rhs <- c(rhs, q(numeric(n)))
    h <- rcdd::makeH(matrix(as.character(g), nrow(g)), as.character(rhs),
                     matrix(as.character(eq), nrow(eq)), as.character(rhs_eq))
    objective <- if (fix_alpha) -side * contrast else q(numeric(n))
    result <- rcdd::lpcdd(h, as.character(objective), minimize = TRUE)
    if (result$solution.type != "Optimal") return(NULL)

    v <- q(result$primal.solution)
    a <- if (fix_alpha) fixed else v[1:4]
    b <- if (fix_alpha) v[1:4] else fixed
    list(alpha = a, beta = b, w0 = if (n == 20L) v[5:20] else NULL,
         ate = b[3] - b[2], residual = q(0), target = prob$p_exact)
  }

  a <- solve_fixed(alpha, TRUE)
  if (!is.null(a) && side == 0) return(a)
  b <- solve_fixed(beta, FALSE)
  if (is.null(a) && is.null(b)) {
    # A numerical optimizer can put a fixed type just off a lower-dimensional
    # face. Try rounded proposals, still checking feasibility entirely in Q.
    rounded <- function(x) q(round(as.numeric(x) * 1e12)) / 1e12
    a <- solve_fixed(rounded(alpha), TRUE)
    if (!is.null(a) && side == 0) return(a)
    b <- solve_fixed(rounded(beta), FALSE)
  }
  if (is.null(a) || (!is.null(b) && side * b$ate > side * a$ate)) b else a
}

.uc_split_box <- function(box, coordinate) {
  side <- if (coordinate <= 4L) "a" else "b"
  i <- if (coordinate <= 4L) coordinate else coordinate - 4L
  lo <- paste0(side, "L")
  hi <- paste0(side, "U")
  mid <- (box[[lo]][i] + box[[hi]][i]) / 2
  children <- list(box, box)
  children[[1L]][[hi]][i] <- mid
  children[[2L]][[lo]][i] <- mid
  children
}

.uc_box_ok_exact <- function(box) {
  q <- gmp::as.bigq
  for (side in c("a", "b")) {
    lo <- q(box[[paste0(side, "L")]])
    hi <- q(box[[paste0(side, "U")]])
    if (any(lo > hi) || sum(lo) > 1 || sum(hi) < 1) return(FALSE)
  }
  TRUE
}

# Every number that a proof supplies must pass this: a plain vector without NA. Without it a value can
# pass a check and then mean something else. A factor or I(2 - 1e-15) is compared by its text but used
# as a number, a matrix used as an index reads (row, column) pairs, and sum() of a bigq drops NA.
.uc_plain <- function(v, na = FALSE) is.numeric(v) && is.null(attributes(v)) && (na || !anyNA(v))

# The same for the bigq values of a proof. An extra class can pass inherits(v, "bigq") and then select
# other methods: c("bigz", "bigq") drops the denominators. So the class must be exactly "bigq", and the
# values are rebuilt from their text, without names or shape. Returns them, or NULL to reject.
.uc_plain_q <- function(v, len) {
  if (!identical(class(v), "bigq")) return(NULL)
  v <- gmp::as.bigq(as.character(v))
  if (length(v) == len && !anyNA(v)) v
}

# Walk a recorded partition from the root. Every node must be reached exactly once and every leaf
# must have a bound. split() gives the two children of a box and bound() the bound of a leaf; both
# return NULL to reject the proof. Returns the smallest bound, or NULL if the proof is not valid.
.uc_replay <- function(tree, root, coordinates, split, bound) {
  boxes <- list(root)
  ids <- 1L
  seen <- rep(FALSE, length(tree))
  lower <- Inf
  while (length(ids)) {
    k <- length(ids)
    i <- ids[k]
    box <- boxes[[k]]
    ids <- ids[-k]
    boxes <- boxes[-k]
    if (i < 1L || i > length(tree) || seen[i]) return(NULL)
    seen[i] <- TRUE
    item <- tree[[i]]
    if (identical(item$type, "split")) {
      if (!.uc_plain(item$children) || length(item$children) != 2L || !.uc_plain(item$coordinate) ||
          length(item$coordinate) != 1L || !item$coordinate %in% coordinates) return(NULL)
      children <- split(item, box)
      if (is.null(children)) return(NULL)
      ids <- c(ids, item$children)
      boxes <- c(boxes, children)
      next
    }
    b <- bound(item, box)
    if (is.null(b)) return(NULL)
    if (!identical(b, Inf) && (identical(lower, Inf) || b < lower)) lower <- b
  }
  if (all(seen)) lower
}

#' Replay a rational branch-and-bound refutation
#'
#' Checks the recorded partition from the root and recomputes each leaf bound
#' in exact arithmetic. Leaves may be outside the simplices, bounded by
#' rational evaluation of proposed duals, or require an exact LP re-solve.
#'
#' There are two kinds of proof. Version 1, from [uc_certify()], is about one
#' given distribution. Version 2, from [uc_ate_confint()], is about all
#' distributions in a region around the observed proportions. Its claim is:
#' every distribution of the model with an effect in `ate_range` has
#' \eqn{2 n\, KL(\hat p \,\|\, p)}{2 n KL(phat || p)} above the cut-off, or, for
#' the box, lies outside the box. The counts, the cut-off (or the box) and the
#' effect range are part of the proof, in `region` and `ate_range`. Check that
#' they are the ones you mean. The proof does **not** show that the region has
#' its nominal coverage.
#' @param proof The `proof` from [uc_certify()] with `exact = TRUE` and
#'   `return_proof = TRUE`, or one of the `exact$proofs` from [uc_ate_confint()]
#'   with `exact = TRUE`.
#' @return For version 1, a list with `valid` and `distance_lb`. A finite lower
#'   bound is a `bigq`, in the residual units of [uc_certify()].
#'
#'   For version 2, a list with `valid`; `residual_lb`, a proved lower bound
#'   (`bigq`) on \eqn{2 n\, KL(\hat p \,\|\, p)}{2 n KL(phat || p)}, or for the box on
#'   `n` times the total excess over its limits, for the distributions in the
#'   claim; the `cutoff` it exceeds; and the `claim` in words, with rounded
#'   numbers. `residual_lb` is `Inf` if no distribution has such an effect.
#' @examples
#' \donttest{
#' b <- uc_ate_confint(c(72, 2, 18, 8, 8, 18, 2, 72), grid_n = 0, exact = TRUE)
#' uc_check_proof(b$exact$proofs[[1]])[c("valid", "claim")]
#' }
#' @export
uc_check_proof <- function(proof) {
  if (is.list(proof) && identical(proof$version, 2L)) return(.uc_check_region_proof(proof))
  invalid <- list(valid = FALSE, distance_lb = NA_real_)
  if (!is.list(proof) || !identical(proof$version, 1L) || !length(proof$tree)) return(invalid)
  tryCatch({
    p_exact <- .uc_plain_q(proof$p, 8L)
    if (is.null(p_exact)) return(invalid)
    p <- .uc_validate_p(p_exact)
    ate <- proof$ate_range
    if (!is.null(ate)) {
      ate <- .uc_plain_q(if (.uc_plain(ate)) gmp::as.bigq(ate) else ate, 2L)
      if (is.null(ate)) return(invalid)
    }
    rows <- if (proof$mode == "relaxation") match(proof$cut_ids, uc_build_cuts()$id) else NULL
    prob <- .uc_bnb_problem(p, proof$mode, rows, ate, p_exact)
    prob$ate_range_q <- ate
    bound <- function(item, box) {
      b <- switch(item$type,
                  simplex = if (.uc_box_ok_exact(box)) 0 else Inf,
                  dual = .uc_safe_bound(prob, box, item$duals),
                  lp = .uc_lpcdd_bound(prob, box),
                  0)
      if (isTRUE(b > 0)) b
    }
    lower <- .uc_replay(proof$tree, .uc_full_box(), 1:8, function(item, box) .uc_split_box(box, item$coordinate), bound)
    if (is.null(lower)) invalid else list(valid = TRUE, distance_lb = lower)
  }, error = function(e) invalid)
}
