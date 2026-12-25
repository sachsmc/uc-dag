# Proofs in rational arithmetic that no law of the model in a confidence region has its effect in a
# given range.
#
# The residual of a law p measures how far it is outside the region: LR(p) = 2 n KL(phat || p), or n
# times the total excess over the limits of the box. The region is residual <= cutoff, where cutoff
# is the critical value, or 0 for the box. A proof is a rational lower bound > cutoff on the residual
# of every law of the model with its effect in the range.
#
# As sum(p) = 1, LR(p) = sum_k f_k(p_k) with f_k(p) = 2 x_k log(phat_k / p) - 2 x_k + 2 n p >= 0. From
# log(p / m) <= p / m - 1, for every m > 0,
#   f_k(p) >= 2 x_k log(phat_k / m) + (2 n - 2 x_k / m) p.
# With m rational, only the logarithm is irrational; it is replaced by a rational lower bound. An
# empty cell has f_k(p) = 2 n p. These are the rows (cell, at = m, intercept, slope).
#
# The search branches on the shares of the types of one variable, in turn Z and Y as in
# .uc_region_bracket(). HiGHS proposes multipliers in floating point; only the bound that
# .uc_leaf_bound() computes from them in rational arithmetic closes a node.

# Rational lower bound on log(r) for rational r > 0 between 2^-1000 and 2^1000, within 2^-75.
# r = 2^e u with 3/4 <= u < 3/2, and log(u) = 2 atanh(t) with t = (u - 1) / (u + 1), so |t| <= 1/5.
# The remainders of the two series are below eps = 2^-120.
.uc_log_lower <- function(r) {
  q <- gmp::as.bigq
  down <- function(v, bits) q(floor(v * q(2)^bits)) / q(2)^bits
  atanh2 <- function(t, terms) {
    s <- 0 * t; pw <- t
    for (i in seq_len(terms)) { s <- s + pw / (2 * i - 1); pw <- pw * t * t }
    2 * s
  }
  eps <- 1 / q(2)^120
  e <- round(log2(as.numeric(r)))
  u <- r / q(2^e)
  e <- e + (u >= q(3) / 2) - (u < q(3) / 4)                    # the same e on every computer
  u <- r / q(2^e)
  t <- down((u - 1) / (u + 1), 100L)
  if (any(u < q(3) / 4 | u >= q(3) / 2)) stop("r is out of range.")
  down(atanh2(t, 25L) - eps + q(e) * (atanh2(q(1) / 3, 40L) + q(e < 0) * eps), 90L)
}

# The region in rationals. The cut-off and the limits of the box are the exact values of the doubles.
.uc_region_rational <- function(region) {
  q <- gmp::as.bigq
  box <- region$method == "box"
  list(method = region$method, counts = q(unname(region$counts)), cutoff = q(if (box) 0 else region$critical_value),
       lower = if (box) q(-region$g[9:16]), upper = if (box) q(region$g[1:8]))
}

# Rows residual_k(p) >= intercept + slope * p for the cells `cell`. `at` is the point of the tangent
# (NA for an empty cell). For the box it is 1 for the upper limit and -1 for the lower one.
.uc_residual_rows <- function(rational, cell, at) {
  q <- gmp::as.bigq
  n <- sum(rational$counts); x <- rational$counts[cell]
  if (rational$method == "box") {
    limit <- rational$lower[cell]
    up <- which(at == 1)
    limit[up] <- rational$upper[cell[up]]
    return(list(intercept = -q(at) * n * limit, slope = q(at) * n))
  }
  intercept <- q(numeric(length(cell))); slope <- rep(2 * n, length(cell))
  pos <- which(x > 0)
  if (length(pos)) {
    m <- q(at[pos])
    slope[pos] <- 2 * n - 2 * x[pos] / m
    intercept[pos] <- 2 * x[pos] * .uc_log_lower(x[pos] / (n * m))
  }
  list(intercept = intercept, slope = slope)
}

# The 32 masses w[x, i, j] (Z type i fastest, then Y type j, then X = x) and the cell each falls in.
.uc_mass_index <- function() {
  rf <- .uc_rf_pairs()
  d <- expand.grid(i = 1:4, j = 1:4, x = 0:1)
  d$cell <- ifelse(d$x == 0, uc_idx(0L, rf$b0[d$j], rf$b0[d$i]), uc_idx(1L, rf$b1[d$j], rf$b1[d$i]))
  d
}

# Rational lower bound on the residual over a box L <= shares <= U of the types branched on, or NULL
# if the leaf is malformed. It is valid for any multipliers >= 0. The masses w >= 0 have sum 1. Let
# M_kl be the mass of type k (branched on) and type l (other variable), and o_l = sum_k M_kl. The
# shares are independent, so L_k o_l <= M_kl <= U_k o_l. Every constraint enters with its multiplier,
# which leaves a constant plus a linear function of w, whose minimum is its smallest coefficient.
.uc_leaf_bound <- function(prob, box, leaf) {
  q <- gmp::as.bigq
  # Each part on its own: c() would turn a bigq into its bytes.
  if (!.uc_plain(leaf$weight) || !.uc_plain(leaf$lower) || !.uc_plain(leaf$upper) || !.uc_plain(leaf$ate) ||
      !(is.null(leaf$row) || .uc_plain(leaf$row))) return(NULL)
  mult <- c(leaf$weight, leaf$lower, leaf$upper, leaf$ate)
  if (length(leaf$weight) != length(leaf$row) || length(leaf$lower) != 16L || length(leaf$upper) != 16L ||
      length(leaf$ate) != 2L || !all(is.finite(mult)) || any(mult < 0) ||
      !all(leaf$row %in% seq_along(prob$cell))) return(NULL)
  d <- prob$index
  slope <- q(numeric(8)); const <- q(0)
  z <- q(leaf$weight); cell <- prob$cell[leaf$row]
  for (k in unique(cell)) {                                    # as residual_k >= 0, weights may sum to less than 1
    i <- which(cell == k); s <- sum(z[i])
    if (s > 1) z[i] <- z[i] / s
    slope[k] <- sum(z[i] * prob$slope[leaf$row[i]])
    const <- const + sum(z[i] * prob$intercept[leaf$row[i]])
  }
  lo <- q(leaf$lower); up <- q(leaf$upper)
  pair <- up - lo
  part <- lo * rep(q(box$L), 4L) - up * rep(q(box$U), 4L)
  for (l in 1:4) { i <- 4L * l - 3:0; pair[i] <- pair[i] + sum(part[i]) }
  a <- q(leaf$ate)
  effect <- q(c(0, -1, 1, 0)) * (a[2L] - a[1L])
  coef <- slope[d$cell] + pair[if (prob$branch == "z") d$i + 4L * (d$j - 1L) else d$j + 4L * (d$i - 1L)] + effect[d$j]
  if (prob$model == "iv") coef <- coef[d$i %in% c(1L, 4L)]
  const + a[1L] * prob$ate_range[1L] - a[2L] * prob$ate_range[2L] + min(coef)
}

# Does the box contain no vector of shares? When branching on the Y types, the effect b3 - b2 must also
# be in the range. For given b2 and b3 the other two shares exist if b2 + b3 is between s[1] and s[2].
.uc_shares_empty <- function(prob, box) {
  q <- gmp::as.bigq
  L <- q(box$L); U <- q(box$U)
  if (any(L > U) || sum(L) > 1 || sum(U) < 1) return(TRUE)
  if (prob$branch == "z") return(FALSE)
  s <- c(1 - U[1L] - U[4L], 1 - L[1L] - L[4L])
  off <- function(v) max(c(s[1L] - v, v - s[2L], q(0)))
  U[3L] - L[2L] - off(U[3L] + L[2L]) < prob$ate_range[1L] || L[3L] - U[2L] + off(L[3L] + U[2L]) > prob$ate_range[2L]
}

.uc_shares_root <- function(branch, model) {
  root <- list(L = numeric(4), U = rep(1, 4))
  if (model == "iv" && branch == "z") root$U[2:3] <- 0
  root
}

.uc_split_shares <- function(box, k, at) {
  children <- list(box, box)
  children[[1L]]$U[k] <- at
  children[[2L]]$L[k] <- at
  children
}

# LP relaxation: minimize the residual over a box. Columns (0-based): mass w (0-31), u (32-39) with
# p = phat + r u, residual by cell s (40-47), shares o of the variable not branched on (48-51).
.uc_residual_lp <- function(region, branch, model, ate_range) {
  x <- unname(region$counts); n <- region$n; ph <- x / n
  lr <- region$method != "box"
  cut <- if (lr) region$critical_value else 0
  lo <- pmax(0, -region$g[9:16]); hi <- pmin(1, region$g[1:8]); r <- hi - lo
  d <- .uc_mass_index()
  uc <- 31L + 1:8; sc <- 39L + 1:8; oc <- 47L + 1:4
  k <- if (branch == "z") d$i else d$j
  l <- if (branch == "z") d$j else d$i

  model_lp <- highs::hi_new_model()
  highs::hi_model_set_ncol(model_lp, 52L)
  highs::hi_model_set_nrow(model_lp, 0L)
  highs::hi_model_set_objective(model_lp, replace(numeric(52), sc + 1L, 1))
  highs::hi_model_set_lower(model_lp, c(numeric(32), rep(-Inf, 8), numeric(12)))
  highs::hi_model_set_upper(model_lp, c(ifelse(model == "iv" & d$i %in% 2:3, 0, Inf), rep(Inf, 20)))
  h <- .uc_highs_solver(model_lp)

  nrows <- 0L
  add_rows <- function(rows) { .uc_highs_add_rows(h, rows); nrows <<- nrows + length(rows) }
  row <- .uc_highs_row
  rows <- list(row(1, 1, 0:31, rep(1, 32)))
  for (e in 1:8) {
    i <- which(d$cell == e) - 1L
    rows <- c(rows, list(row(ph[e], ph[e], c(i, uc[e]), c(rep(1, length(i)), -r[e]))))
  }
  for (e in 1:4) rows <- c(rows, list(row(0, 0, c(which(l == e) - 1L, oc[e]), c(rep(1, 8), -1))))
  box0 <- length(rows)
  for (e in 1:4) for (g in 1:4) {
    i <- which(k == e & l == g) - 1L
    rows <- c(rows, list(row(0, Inf, i, c(1, 1)), row(-Inf, 0, c(i, oc[g]), c(1, 1, -1))))
  }
  ate0 <- length(rows)
  i <- which(d$j %in% 2:3)
  rows <- c(rows, list(row(ate_range[1L], ate_range[2L], i - 1L, ifelse(d$j[i] == 3, 1, -1))))
  add_rows(rows)
  fixed <- nrows

  f <- function(p, e) { v <- (p - ph[e]) / ph[e]; ifelse(x[e] > 0, 2 * x[e] * (v - log1p(v)), 2 * n * p) }
  cell <- integer(0); at <- numeric(0)
  add_residual <- function(e, m) {                             # a is the height of the row at p = phat
    if (lr) {
      b <- ifelse(x[e] > 0, 2 * n * (1 - ph[e] / m), 2 * n)
      a <- ifelse(x[e] > 0, f(m, e) + b * (ph[e] - m), 0)
    } else {
      b <- m * n
      a <- b * (ph[e] - ifelse(m > 0, hi[e], lo[e]))
    }
    add_rows(Map(function(e, a, b) row(a, Inf, c(sc[e], uc[e]), c(1, -b * r[e])), e, a, b))
    cell <<- c(cell, e); at <<- c(at, m)
  }
  short <- function(m) { g <- 2^(20 - floor(log2(m))); round(m * g) / g }   # few digits keep the rationals small
  if (lr) {
    for (e in which(x > 0)) add_residual(rep(e, 6L), short(seq(sqrt(lo[e]), sqrt(hi[e]), length.out = 6L)^2))
    if (any(x == 0)) add_residual(which(x == 0), rep(NA_real_, sum(x == 0)))
  } else add_residual(rep(1:8, 2L), rep(c(1, -1), each = 8L))

  now <- list(L = numeric(4), U = rep(1, 4))
  set_box <- function(box) {
    for (s in 1:2) for (e in which(box[[s]] != now[[s]])) for (g in 1:4) {
      highs::hi_solver_set_coeff(h, box0 + 8L * (e - 1L) + 2L * (g - 1L) + s - 1L, oc[g], -box[[s]][e])
    }
    now <<- box
  }
  lps <- 0L
  run <- function() {
    lps <<- lps + 1L
    highs::hi_solver_run(h)
    highs::hi_solver_status(h)
  }
  # Smallest residual over a box, after at most `rounds` rounds of tangents. NULL if the LP failed.
  # inside: more tangents would not help.
  solve <- function(box, rounds) {
    set_box(box)
    res <- NULL
    for (it in 0:rounds) {
      st <- run()
      if (st != .uc_hi_optimal) { highs::hi_solver_clear_solver(h); st <- run() }
      sol <- if (st == .uc_hi_optimal) highs::hi_solver_get_solution(h)
      v <- sol$col_value; y <- sol$row_dual
      if (length(v) != 52L || length(y) != nrows || !all(is.finite(c(v, y)))) break
      M <- matrix(v[1:16] + v[17:32], 4L)
      gap <- abs(M - outer(rowSums(M), colSums(M)))
      s <- v[sc + 1L]
      res <- list(value = sum(s), dual = y, inside = !lr, shares = if (branch == "z") rowSums(M) else colSums(M),
                  gap = if (branch == "z") rowSums(gap) else colSums(gap))
      if (!lr || res$value > cut) break
      p <- pmax(ph + r * v[uc + 1L], lo * 1e-3)
      fk <- f(p, 1:8)
      if (sum(fk) <= cut) { res$inside <- TRUE; break }
      e <- which(fk - s > (sum(fk) - cut) / 32 & x > 0)
      if (!length(e)) break
      add_residual(e, short(p[e]))
    }
    res
  }
  # Multipliers for .uc_leaf_bound().
  by_type <- as.integer(t(matrix(1:16, 4L)))                   # the box rows run over l fastest, a leaf over k
  leaf <- function(y) {
    z <- y[-seq_len(fixed)]; used <- which(z > 0)
    b <- matrix(y[box0 + 1:32], 2L)[, by_type]
    a <- y[ate0 + 1L]
    list(type = "dual", row = used, weight = z[used], lower = pmax(b[1L, ], 0), upper = pmax(-b[2L, ], 0), ate = pmax(c(a, -a), 0))
  }
  list(solve = solve, leaf = leaf, cut = cut, rows = function() list(cell = cell, at = at), count = function() lps)
}

# Try to prove that no law of the model in `region` has its effect in ate_range = c(lo, hi) (doubles or
# bigq). Two searches run in turn, depth first; the first to close all its nodes gives the proof. For
# model "none" the types need not be independent, so there is one node and nothing to branch on.
# Returns list(proved, proof, nodes, lps). Not proved does not mean that there is such a law.
.uc_region_exclude <- function(region, ate_range, model = c("uc", "iv", "none"), max_nodes = 4000L, time_limit = Inf) {
  model <- match.arg(model)
  remaining <- .uc_deadline(time_limit)
  rational <- .uc_region_rational(region)
  ate_range <- gmp::as.bigq(ate_range)

  search <- function(branch) {
    t <- new.env(parent = emptyenv())
    t$lp <- .uc_residual_lp(region, branch, model, as.numeric(ate_range))
    none <- gmp::as.bigq(integer(0))
    t$prob <- list(branch = branch, model = model, ate_range = ate_range, index = .uc_mass_index(),
                   cell = integer(0), intercept = none, slope = none)
    t$tree <- list(); t$open <- list(); t$stuck <- FALSE
    push(t, .uc_shares_root(branch, model), 1L, 60L)
    t
  }
  update_rows <- function(t) {                                 # rational versions of the new rows of the LP
    rows <- t$lp$rows()
    new <- setdiff(seq_along(rows$cell), seq_along(t$prob$cell))
    if (length(new)) {
      add <- .uc_residual_rows(rational, rows$cell[new], rows$at[new])
      t$prob$intercept <- c(t$prob$intercept, add$intercept)
      t$prob$slope <- c(t$prob$slope, add$slope)
      t$prob$cell <- rows$cell
    }
  }
  # Close the node `id`, or put it on the stack.
  push <- function(t, box, id, rounds) {
    if (.uc_shares_empty(t$prob, box)) { t$tree[[id]] <- list(type = "empty"); return(invisible()) }
    s <- if (remaining() > 0) t$lp$solve(box, rounds)
    if (!is.null(s) && s$value > t$lp$cut) {
      update_rows(t)
      leaf <- t$lp$leaf(s$dual)
      if (isTRUE(.uc_leaf_bound(t$prob, box, leaf) > rational$cutoff)) { t$tree[[id]] <- leaf; return(invisible()) }
    }
    t$tree[[id]] <- list(type = "open")
    t$open[[length(t$open) + 1L]] <- list(box = box, id = id, s = s, refined = rounds > 2L)
  }
  step <- function(t) {
    nd <- t$open[[length(t$open)]]; t$open[[length(t$open)]] <- NULL
    box <- nd$box; width <- box$U - box$L
    i <- which.max(width); at <- (box$L[i] + box$U[i]) / 2
    if (model == "none" || width[i] < 1e-7) { t$stuck <- TRUE; return(invisible()) }
    if (!is.null(nd$s)) {
      e <- replace(nd$s$gap, width < 1e-7, -1)
      if (max(e) < 1e-7 && !nd$s$inside && !nd$refined) return(push(t, box, nd$id, 60L))
      if (max(e) >= 1e-7) {
        i <- which.max(e)
        at <- min(max(nd$s$shares[i], box$L[i] + 0.15 * width[i]), box$U[i] - 0.15 * width[i])
      }
    }
    at <- round(at * 2^30) / 2^30
    ids <- length(t$tree) + 1:2
    t$tree[[nd$id]] <- list(type = "split", coordinate = i, at = at, children = ids)
    children <- .uc_split_shares(box, i, at)
    t$tree[ids] <- list(list(type = "open"))
    for (s in 1:2) push(t, children[[s]], ids[s], 2L)
  }

  nodes <- 0L
  trees <- lapply(if (model == "none") "z" else c("z", "y"), search)
  repeat {
    closed <- Filter(function(t) !t$stuck && !length(t$open), trees)
    active <- Filter(function(t) !t$stuck, trees)
    if (length(closed) || !length(active) || nodes >= max_nodes || remaining() <= 0) break
    for (t in active) {
      if (nodes >= max_nodes) break
      step(t)
      nodes <- nodes + 1L
      if (!length(t$open)) break
    }
  }
  proof <- NULL
  if (length(closed)) {
    t <- closed[[1L]]
    used <- sort(unique(unlist(lapply(t$tree, `[[`, "row"))))
    rows <- t$lp$rows()
    proof <- list(version = 2L, region = rational, model = model, ate_range = ate_range, branch = t$prob$branch,
                  rows = list(cell = rows$cell[used], at = rows$at[used],
                              intercept = t$prob$intercept[used], slope = t$prob$slope[used]),
                  tree = lapply(t$tree, function(z) { if (!is.null(z$row)) z$row <- match(z$row, used); z }))
  }
  list(proved = !is.null(proof), proof = proof, nodes = nodes, lps = sum(vapply(trees, function(t) t$lp$count(), 0L)))
}

# Replay a proof of .uc_region_exclude(). Everything except the multipliers and the splits is checked
# or recomputed here from the counts, the cut-off and the effect range. Types are checked too; see
# .uc_plain() and .uc_plain_q(). Only the checked copies of the fields are used.
.uc_check_region_proof <- function(proof) {
  invalid <- list(valid = FALSE, residual_lb = NA_real_, cutoff = NA_real_, claim = NA_character_)
  tryCatch({
    given <- proof$region; model <- proof$model; branch <- proof$branch
    cell <- proof$rows$cell; at <- proof$rows$at
    one_of <- function(v, choices) is.character(v) && is.null(attributes(v)) && length(v) == 1L && v %in% choices
    if (!one_of(given$method, c("lr", "lr_chisq", "lr_finite", "box")) || !one_of(model, c("uc", "iv", "none")) ||
        !one_of(branch, c("z", "y"))) return(invalid)
    box <- given$method == "box"
    ate <- .uc_plain_q(proof$ate_range, 2L)
    r <- list(method = given$method, counts = .uc_plain_q(given$counts, 8L), cutoff = .uc_plain_q(given$cutoff, 1L),
              lower = if (box) .uc_plain_q(given$lower, 8L), upper = if (box) .uc_plain_q(given$upper, 8L))
    if (is.null(ate) || is.null(r$counts) || is.null(r$cutoff) || (box && (is.null(r$lower) || is.null(r$upper)))) return(invalid)
    ok <- all(r$counts >= 0) && all(gmp::denominator(r$counts) == 1) && sum(r$counts) > 0 && r$cutoff >= 0 &&
      ate[1L] <= ate[2L] && .uc_plain(cell) && all(cell %in% 1:8) && .uc_plain(at, na = TRUE) && length(at) == length(cell)
    if (box) ok <- ok && r$cutoff == 0 && all(at %in% c(1, -1))
    else ok <- ok && all(at[(r$counts > 0)[cell]] > 0)
    if (!isTRUE(ok)) return(invalid)
    again <- NULL
    if (length(cell)) {
      again <- .uc_residual_rows(r, cell, at)
      for (v in c("intercept", "slope")) {
        stated <- .uc_plain_q(proof$rows[[v]], length(cell))
        if (is.null(stated) || !isTRUE(all(stated == again[[v]]))) return(invalid)
      }
    }
    prob <- list(branch = branch, model = model, ate_range = ate, index = .uc_mass_index(),
                 cell = cell, intercept = again$intercept, slope = again$slope)
    split <- function(item, box) {
      # Without independence the bound holds only for the whole range of the shares.
      if (model == "none" || !.uc_plain(item$at) || length(item$at) != 1L || item$at < 0 || item$at > 1) return(NULL)
      .uc_split_shares(box, item$coordinate, item$at)
    }
    bound <- function(item, box) {
      b <- switch(item$type, empty = if (.uc_shares_empty(prob, box)) Inf, dual = .uc_leaf_bound(prob, box, item))
      if (identical(b, Inf) || isTRUE(b > r$cutoff)) b
    }
    lower <- .uc_replay(proof$tree, .uc_shares_root(branch, model), 1:4, split, bound)
    if (is.null(lower)) return(invalid)
    num <- function(v) format(as.numeric(v), digits = 10L, trim = TRUE)
    claim <- paste0(c(uc = "Every law of the UC model", iv = "Every law of the IV model", none = "Every law")[[model]],
                    " with an effect in [", num(ate[1L]), ", ", num(ate[2L]), "] ",
                    if (box) "is outside the box" else paste0("has 2 n KL(phat || p) > ", num(r$cutoff)),
                    ", for the counts ", paste(format(r$counts), collapse = ", "), ".")
    list(valid = TRUE, residual_lb = lower, cutoff = r$cutoff, claim = claim)
  }, error = function(e) invalid)
}
