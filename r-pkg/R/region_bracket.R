# Largest or smallest ATE over all model laws in a confidence region for p.
#
# Spatial branch-and-bound. Two searches run in turn: one branches on the shares of the Z types
# (alpha), the other on the shares of the Y types (beta). With one of the two fixed, the problem is
# a linear program (plus the convex region), so the other never needs a box. The outer bound is the
# better of the two searches. Everything is computed in floating point.

# HiGHS model status codes used below. Every other code counts as an LP failure.
.uc_hi_optimal <- 7L
.uc_hi_infeasible <- 8L

# A HiGHS solver object with the options used here.
.uc_highs_solver <- function(model) {
  h <- highs::hi_new_solver(model)
  for (o in list(list("output_flag", FALSE), list("threads", 1L), list("presolve", "off"), list("solver", "simplex"),
                 list("simplex_iteration_limit", 20000L),
                 list("primal_feasibility_tolerance", 1e-9), list("dual_feasibility_tolerance", 1e-9))) {
    highs::hi_solver_set_option(h, o[[1L]], o[[2L]])
  }
  # HiGHS refuses threads = 1 if the session already started its thread pool with another number.
  # The simplex method used here is serial in any case.
  if (highs::hi_solver_run(h) < 0L) highs::hi_solver_set_option(h, "threads", 0L)
  h
}

.uc_highs_row <- function(lo, up, i, v) list(lo = lo, up = up, i = as.integer(i), v = as.numeric(v))

.uc_highs_add_rows <- function(h, rows) {
  len <- vapply(rows, function(z) length(z$i), 0L)
  st <- highs::hi_solver_add_rows(h, vapply(rows, `[[`, 0, "lo"), vapply(rows, `[[`, 0, "up"),
                                  cumsum(c(0L, len))[seq_along(len)],
                                  unlist(lapply(rows, `[[`, "i")), unlist(lapply(rows, `[[`, "v")))
  if (st < 0L) stop("HiGHS could not add rows to the linear program.")
}

# The relaxation for one search, as a HiGHS object that is updated in place and keeps its basis.
#
# Columns (0-based): mass w[x, i, j] at 16 x + (i - 1) + 4 (j - 1), for X = x, Z type i, Y type j;
# u (32-39) with p = phat + r u, where r is the width of the range of each cell; s (40-47), the
# contribution of each cell to LR; alpha (48-51); beta (52-55).
#
# Likelihood region: as sum(p) = 1, LR(p) = sum_k f_k(p_k) with f_k(p) = 2 x_k log(phat_k / p) -
# 2 x_k + 2 n p, convex and >= 0. The rows are sum(s) <= c and tangents s_k >= f_k(m) + f_k'(m)
# (p_k - m), which hold for every p and so for every node. An empty cell has f_k = 2 n p.
.uc_region_lp <- function(region, branch, sgn, iv, ate_range, remaining) {
  x <- unname(region$counts); n <- region$n; ph <- x / n; crit <- region$critical_value
  lr <- region$method != "box"
  lo <- pmax(0, -region$g[9:16]); hi <- pmin(1, region$g[1:8]); r <- hi - lo
  pos <- which(x > 0); zero <- which(x == 0)
  tol <- 1e-3 * crit
  rf <- .uc_rf_pairs()
  w <- function(x, i, j) 16L * x + (i - 1L) + 4L * (j - 1L)
  uc <- 31L + 1:8; sc <- 39L + 1:8; ac <- 47L + 1:4; bc <- 51L + 1:4

  model <- highs::hi_new_model()
  highs::hi_model_set_ncol(model, 56L)
  highs::hi_model_set_nrow(model, 0L)
  highs::hi_model_set_objective(model, replace(numeric(56), bc[2:3] + 1L, c(sgn, -sgn)))
  cl <- c(numeric(32), (lo - ph) / r, numeric(16))
  cu <- c(rep(1, 32), (hi - ph) / r, if (lr) replace(numeric(8), pos, crit) else numeric(8), rep(1, 8))
  if (iv) cu[ac[2:3] + 1L] <- 0
  highs::hi_model_set_lower(model, cl)
  highs::hi_model_set_upper(model, cu)
  h <- .uc_highs_solver(model)

  nrows <- 0L
  add_rows <- function(rows) { .uc_highs_add_rows(h, rows); nrows <<- nrows + length(rows) }
  row <- .uc_highs_row
  rows <- list(row(1, 1, 0:31, rep(1, 32)))
  for (k in 1:8) {
    d <- c((k - 1L) %% 2L, ((k - 1L) %/% 2L) %% 2L, (k - 1L) %/% 4L)
    rz <- which((if (d[1L] == 0L) rf$b0 else rf$b1) == d[3L])
    ry <- which((if (d[1L] == 0L) rf$b0 else rf$b1) == d[2L])
    i <- c(outer(rz, ry, function(i, j) w(d[1L], i, j)))
    rows <- c(rows, list(row(ph[k], ph[k], c(i, uc[k]), c(rep(1, length(i)), -r[k]))))
  }
  for (i in 1:4) rows <- c(rows, list(row(0, 0, c(w(0L, i, 1:4), w(1L, i, 1:4), ac[i]), c(rep(1, 8), -1))))
  for (j in 1:4) rows <- c(rows, list(row(0, 0, c(w(0L, 1:4, j), w(1L, 1:4, j), bc[j]), c(rep(1, 8), -1))))
  # Box rows L_k o_l <= M_kl <= U_k o_l; k is the type branched on, o the shares of the other variable.
  oc <- if (branch == "z") bc else ac
  box0 <- length(rows)
  for (k in 1:4) for (l in 1:4) {
    i <- if (branch == "z") c(w(0L, k, l), w(1L, k, l)) else c(w(0L, l, k), w(1L, l, k))
    rows <- c(rows, list(row(0, Inf, i, c(1, 1)), row(-Inf, 0, c(i, oc[l]), c(1, 1, -1))))
  }
  if (!is.null(ate_range)) rows <- c(rows, list(row(ate_range[1L], ate_range[2L], bc[2:3], c(-1, 1))))
  if (lr) {
    lr_row <- length(rows)
    rows <- c(rows, list(row(-Inf, crit, c(sc[pos], uc[zero]), c(rep(1, length(pos)), 2 * n * r[zero]))))
  }
  add_rows(rows)

  f <- function(p, k) { d <- (p - ph[k]) / ph[k]; 2 * x[k] * (d - log1p(d)) }
  tangents <- 0L
  add_tangents <- function(k, m) {
    b <- 2 * n * (1 - ph[k] / m)
    add_rows(Map(function(k, b, g) row(g, Inf, c(sc[k], uc[k]), c(1, -b * r[k])), k, b, f(m, k) + b * (ph[k] - m)))
    tangents <<- tangents + length(k)
  }
  if (lr) for (k in pos) add_tangents(rep(k, 6L), seq(sqrt(lo[k]), sqrt(hi[k]), length.out = 6L)^2)

  # Does the LP solution v meet LR <= cut + tol? If not, add tangents where it violates them.
  refine <- function(v, cut) {
    if (!lr) return(TRUE)
    p <- pmax(ph + r * v[uc + 1L], lo)
    fk <- f(p[pos], pos)
    if (sum(fk) + 2 * n * sum(p[zero]) <= cut + tol) return(TRUE)
    k <- which(fk - v[sc[pos] + 1L] > tol / 32)
    if (length(k)) add_tangents(pos[k], p[pos[k]])
    FALSE
  }

  L <- numeric(4); U <- rep(1, 4)
  set_box <- function(box) {
    for (k in 1:4) {
      new <- c(box$L[k], box$U[k]); old <- c(L[k], U[k])
      for (e in 1:2) if (new[e] != old[e]) {
        for (l in 1:4) highs::hi_solver_set_coeff(h, box0 + 8L * (k - 1L) + 2L * (l - 1L) + e - 1L, oc[l], -new[e])
      }
    }
    L <<- box$L; U <<- box$U
  }

  lps <- 0L; failures <- 0L
  run <- function() {
    lps <<- lps + 1L
    highs::hi_solver_run(h)
    highs::hi_solver_status(h)
  }
  # Optimum over a box after at most `rounds` rounds of tangents. status: "ok", "infeasible" or
  # "failed"; value: bound on sgn * ATE; inside: the solution meets the region constraint.
  # Any LP solved on the way gives a valid bound, so the last one is kept if a later one fails.
  solve <- function(box, rounds, below = -Inf, shrink = FALSE) {
    set_box(box)
    cut <- if (shrink) crit - tol else crit
    if (shrink && lr) {
      highs::hi_solver_change_constraint_bounds(h, lr_row, -Inf, cut)
      on.exit(highs::hi_solver_change_constraint_bounds(h, lr_row, -Inf, crit))
    }
    res <- list(status = "failed", value = NA_real_, x = NULL, inside = FALSE)
    for (it in 0:rounds) {
      if (it > 0L && remaining() <= 0) break
      st <- run()
      if (st != .uc_hi_optimal && st != .uc_hi_infeasible) {
        highs::hi_solver_clear_solver(h)
        st <- run()
      }
      if (st == .uc_hi_infeasible) return(list(status = "infeasible", value = -Inf, x = NULL, inside = TRUE))
      v <- if (st == .uc_hi_optimal) highs::hi_solver_get_solution(h)$col_value
      if (is.null(v) || length(v) != 56L || !all(is.finite(v))) {
        failures <<- failures + 1L
        break
      }
      res <- list(status = "ok", value = sgn * (v[bc[3L] + 1L] - v[bc[2L] + 1L]), x = v, inside = FALSE)
      if (res$value <= below) break
      if (refine(v, cut)) { res$inside <- TRUE; break }
    }
    res
  }
  list(solve = solve, count = function() c(lps = lps, failures = failures, tangents = tangents))
}

# The law of the model given by shares alpha, beta and the mass w0 of each pair of types with X = 0.
.uc_law_from_types <- function(alpha, beta, w0) {
  rf <- .uc_rf_pairs()
  w1 <- outer(alpha, beta) - w0
  p <- numeric(8)
  for (i in 1:4) for (j in 1:4) {
    k0 <- uc_idx(0L, rf$b0[j], rf$b0[i]); k1 <- uc_idx(1L, rf$b1[j], rf$b1[i])
    p[k0] <- p[k0] + w0[i, j]
    p[k1] <- p[k1] + w1[i, j]
  }
  p
}

# Largest (`side = "upper"`) or smallest ATE over all laws of the model in `region`.
#
# region     result of uc_confidence_region().
# model      "uc", or "iv": the two Z types that respond to X get share zero.
# ate_range  NULL, or c(lo, hi): only decide whether some law in the region has its effect in
#            [lo, hi]. The search stops at the first such law.
# gap_tol    target for |outer - inner|; not used with ate_range.
# max_nodes  nodes expanded, both searches together.
# time_limit seconds, checked between LPs.
#
# Returns a list:
#   status    "compatible" (a law was found), "no_compatible_law" (every node was excluded) or
#             "unresolved"; with ate_range "allowed", "excluded" or "unresolved".
#   outer     no law in the region has a more extreme effect (floating point). A search that stops
#             early only gives a wider value. NA if there is no compatible law.
#   inner     effect of `witness`; NA if none was found.
#   witness   alpha, beta, w0 (mass with X = 0 by Z type and Y type), law and ate.
#   complete  the search finished: outer and inner within gap_tol, or no compatible law, or the
#             ate_range question decided.
#   nodes, lps, tangents, lp_failures.
#
# A witness is recomputed as a law of the model: w0 is clipped to [0, alpha beta'], so the law has
# exactly the shares alpha and beta up to rounding. It counts only if this law is in the region
# with tolerance 1e-7 on the LR scale (1e-8 on the probabilities for the box), and its effect in
# ate_range with tolerance 1e-9.
.uc_region_bracket <- function(region, side = c("upper", "lower"), model = c("uc", "iv"), ate_range = NULL,
                               gap_tol = 5e-3, max_nodes = 4000L, time_limit = Inf) {
  if (!inherits(region, "uc_confidence_region")) stop("region must be a result of uc_confidence_region().")
  side <- match.arg(side); model <- match.arg(model)
  gap_tol <- .uc_nonnegative_scalar(gap_tol, "gap_tol")
  max_nodes <- .uc_nonnegative_scalar(max_nodes, "max_nodes", allow_inf = TRUE, whole = TRUE)
  remaining <- .uc_deadline(time_limit)
  if (!is.null(ate_range)) {
    if (!is.numeric(ate_range) || length(ate_range) != 2L || !all(is.finite(ate_range)) || ate_range[1L] > ate_range[2L]) {
      stop("ate_range must be c(lo, hi) with finite lo <= hi.")
    }
  }
  sgn <- if (side == "upper") 1 else -1
  iv <- model == "iv"
  member_tol <- if (region$method == "box") 1e-8 else 1e-7

  inc <- -Inf; witness <- NULL; nodes <- 0L
  lp <- lapply(c("z", "y"), function(b) .uc_region_lp(region, b, sgn, iv, ate_range, remaining))
  names(lp) <- c("z", "y")

  # Best effect with the shares of the Z types fixed: a linear program.
  attain <- function(alpha) {
    if (remaining() <= 0) return(invisible())
    alpha <- pmax(0, alpha)
    alpha[alpha < 1e-9] <- 0
    if (iv) alpha[2:3] <- 0
    if (sum(alpha) <= 0) return(invisible())
    alpha <- alpha / sum(alpha)
    s <- lp$z$solve(list(L = alpha, U = alpha), 40L, below = inc, shrink = TRUE)
    if (s$status != "ok") return(invisible())
    beta <- pmax(0, s$x[53:56]); beta <- beta / sum(beta)
    v <- sgn * (beta[3L] - beta[2L])
    if (v <= inc) return(invisible())
    w0 <- pmin(pmax(matrix(s$x[1:16], 4L), 0), outer(alpha, beta))
    law <- .uc_law_from_types(alpha, beta, w0)
    if (!.uc_region_contains(region, law, member_tol)) return(invisible())
    if (!is.null(ate_range) && (sgn * v < ate_range[1L] - 1e-9 || sgn * v > ate_range[2L] + 1e-9)) return(invisible())
    inc <<- v
    witness <<- list(alpha = alpha, beta = beta, w0 = w0, law = stats::setNames(law, .uc_cells), ate = sgn * v)
  }

  # A search tree: open nodes with their bounds, and the largest bound among closed nodes.
  tree <- function(b) {
    t <- new.env(parent = emptyenv())
    t$branch <- b; t$lp <- lp[[b]]
    t$ub <- numeric(0); t$node <- list(); t$closed <- -Inf
    root <- list(L = numeric(4), U = rep(1, 4))
    if (iv && b == "z") root$U[2:3] <- 0
    push(t, root, 1, 60L)
    t
  }
  # Solve a node and store it. An LP failure keeps the bound of the parent.
  push <- function(t, box, parent, rounds) {
    s <- if (remaining() > 0) t$lp$solve(box, rounds) else list(status = "failed")
    if (s$status == "infeasible") return(invisible())
    v <- if (s$status == "ok") min(s$value, parent) else parent
    if (v <= inc + gap_tol) { t$closed <- max(t$closed, v); return(invisible()) }
    t$ub <- c(t$ub, v)
    t$node[[length(t$ub)]] <- list(box = box, x = s$x, inside = isTRUE(s$inside), refined = rounds > 2L)
  }
  # Bound of a tree. It must not be below an attained effect. If it is, an LP answer was wrong and
  # the tree proves nothing.
  bound <- function(t) {
    b <- max(t$closed, t$ub)
    if (b < inc - 1e-6) 1 else b
  }
  shares <- function(t, x) if (t$branch == "z") x[49:52] else x[53:56]
  step <- function(t) {
    k <- which.max(t$ub)
    v <- t$ub[k]; nd <- t$node[[k]]
    t$ub <- t$ub[-k]; t$node[[k]] <- NULL
    if (!is.null(nd$x)) {
      attain(nd$x[49:52])
      if (is.finite(inc) && (!is.null(ate_range) || v <= inc + gap_tol)) { t$closed <- max(t$closed, v); return(invisible()) }
    }
    nodes <<- nodes + 1L
    box <- nd$box; width <- box$U - box$L
    if (max(width) < 1e-9) { t$closed <- max(t$closed, v); return(invisible()) }
    i <- which.max(width); at <- (box$L[i] + box$U[i]) / 2
    if (!is.null(nd$x)) {
      a <- shares(t, nd$x)
      M <- matrix(nd$x[1:16] + nd$x[17:32], 4L)
      e <- abs(M - outer(nd$x[49:52], nd$x[53:56]))
      e <- if (t$branch == "z") rowSums(e) else colSums(e)
      e[width < 1e-9] <- -1
      if (max(e) < 1e-7 && !nd$inside && !nd$refined) return(push(t, box, v, 60L))   # only the region is violated: more tangents
      if (max(e) >= 1e-7) {
        i <- which.max(e)
        at <- min(max(a[i], box$L[i] + 0.15 * width[i]), box$U[i] - 0.15 * width[i])
      }
    }
    for (q in 1:2) {
      nb <- box
      if (q == 1L) nb$U[i] <- at else nb$L[i] <- at
      if (sum(nb$L) > 1 + 1e-12 || sum(nb$U) < 1 - 1e-12) next
      push(t, nb, v, 2L)
    }
  }

  trees <- list(tree("z"), tree("y"))
  outer_bound <- function() min(bound(trees[[1L]]), bound(trees[[2L]]))
  finished <- function() {
    if (!is.null(ate_range) && is.finite(inc)) return(TRUE)
    b <- outer_bound()
    b == -Inf || b <= inc + gap_tol
  }
  repeat {
    open <- FALSE
    for (t in trees) {
      if (finished() || nodes >= max_nodes || remaining() <= 0) { open <- FALSE; break }
      if (!length(t$ub)) next
      open <- TRUE
      step(t)
    }
    if (!open) break
  }

  ub <- max(outer_bound(), inc)
  done <- finished()
  status <- if (is.finite(inc)) c("compatible", "allowed") else if (ub == -Inf) c("no_compatible_law", "excluded") else rep("unresolved", 2L)
  cnt <- lp$z$count() + lp$y$count()
  list(status = status[if (is.null(ate_range)) 1L else 2L], side = side, model = model, ate_range = ate_range,
       outer = if (ub == -Inf) NA_real_ else sgn * ub, inner = if (is.finite(inc)) sgn * inc else NA_real_,
       witness = witness, complete = done, nodes = nodes, lps = cnt[["lps"]], tangents = cnt[["tangents"]],
       lp_failures = cnt[["failures"]])
}
