# Confidence set for the ATE: every effect compatible with some law in a confidence region for p.

.uc_no_gaps <- matrix(numeric(0), 0L, 2L, dimnames = list(NULL, c("lower", "upper")))

# Range of the Manski bounds over the region. The upper bound is P(X = Y), the lower one P(X = Y) - 1.
# 2 n KL(phat || p) is at least the same divergence for the two-cell table (X = Y or not), with
# equality for some p, so the likelihood region reduces to a range for one cell.
.uc_region_manski <- function(region) {
  same <- c(TRUE, FALSE, FALSE, TRUE, TRUE, FALSE, FALSE, TRUE)
  if (region$method == "box") {
    hi <- region$g[1:8]; lo <- -region$g[9:16]
    q <- c(max(sum(lo[same]), 1 - sum(hi[!same])), min(sum(hi[same]), 1 - sum(lo[!same])))
  } else {
    r <- .uc_lr_cell_range(c(sum(region$counts[same]), sum(region$counts[!same]), numeric(6)), region$critical_value)
    q <- c(r$lo[1L], r$hi[1L])
  }
  c(q[1L] - 1, q[2L])
}

# Combine the lower and upper search of .uc_region_bracket(). Either search can show that no law is
# compatible, and so can outer bounds that cross. An attained effect must lie within both outer
# bounds. If it does not, an LP answer was wrong, and the search that contradicts it proves nothing.
.uc_region_ends <- function(lower, upper) {
  attained <- c(lower$inner, upper$inner)
  attained <- attained[!is.na(attained)]
  none <- c(lower$status, upper$status) == "no_compatible_law"
  ends <- c(lower$outer, upper$outer)
  complete <- c(lower = lower$complete, upper = upper$complete)
  if (!length(attained)) {
    rejected <- any(none) || ends[1L] > ends[2L] + 1e-6
    return(list(status = if (rejected) "model_rejected" else "unresolved", attained = attained,
                interval = if (rejected) c(NA_real_, NA_real_) else range(ends),
                complete = if (rejected) c(lower = TRUE, upper = TRUE) else complete))
  }
  wrong <- none | c(min(attained) < ends[1L] - 1e-6, max(attained) > ends[2L] + 1e-6)
  ends[wrong] <- c(-1, 1)[wrong]
  list(status = "ok", attained = attained, interval = range(ends, attained), complete = complete & !wrong)
}

# Gaps between the attained effects ends[1] < ends[2]. Each point of a grid is tested on its own. A
# run of excluded points is then tested as one interval, and split if an effect is found in it. Last,
# the ends of each excluded interval are moved outwards by bisection, to within gap_tol of an
# attained effect. Every reported gap is a union of touching intervals that were each excluded.
.uc_region_gaps <- function(region, ends, grid_n, gap_tol, max_nodes, remaining) {
  finished <- TRUE
  attained <- ends
  ask <- function(a, b, side = "upper", share = 1) {
    time <- remaining() / share
    s <- if (time > 0) {
      .uc_region_bracket(region, side, ate_range = c(a, b), max_nodes = max_nodes, time_limit = time)
    } else list(status = "unresolved")
    if (s$status == "unresolved") finished <<- FALSE
    if (s$status == "allowed") attained <<- c(attained, s$inner)
    s
  }
  grid <- seq(ends[1L], ends[2L], length.out = grid_n)
  status <- rep("allowed", grid_n)
  for (k in seq_len(grid_n)[-c(1L, grid_n)]) status[k] <- ask(grid[k], grid[k], share = grid_n - k + 1)$status

  confirm <- function(g) {
    if (!length(g)) return(NULL)
    a <- g[1L]; b <- g[length(g)]
    s <- if (a < b) ask(a, b) else list(status = "excluded")
    switch(s$status, excluded = list(c(a, b)), unresolved = NULL,
           c(confirm(g[g < s$inner - 1e-8]), confirm(g[g > s$inner + 1e-8])))
  }
  # Move the end `a` of an excluded interval towards the nearest attained effect on side sgn.
  widen <- function(a, sgn) {
    near <- sgn * min(sgn * attained[sgn * attained > sgn * a])
    while (sgn * (near - a) > gap_tol) {
      mid <- (a + near) / 2
      s <- ask(min(a, mid), max(a, mid), if (sgn > 0) "lower" else "upper")
      if (s$status == "excluded") a <- mid
      else if (s$status == "allowed" && sgn * s$inner > sgn * a) near <- s$inner
      else break
    }
    a
  }
  r <- rle(status); last <- cumsum(r$lengths)
  gaps <- NULL
  for (i in which(r$values == "excluded")) gaps <- c(gaps, confirm(grid[(last[i] - r$lengths[i] + 1L):last[i]]))
  gaps <- lapply(gaps, function(g) c(widen(g[1L], -1), widen(g[2L], 1)))

  # Two runs with an undecided point in between can grow into each other.
  m <- .uc_no_gaps
  for (g in gaps[order(vapply(gaps, `[`, 0, 1L))]) {
    k <- nrow(m)
    if (k && g[1L] <= m[k, 2L]) m[k, 2L] <- max(m[k, 2L], g[2L]) else m <- rbind(m, g, deparse.level = 0L)
  }
  list(gaps = m[m[, 2L] > m[, 1L], , drop = FALSE], finished = finished, grid = data.frame(ate = grid, status = status))
}

# Proofs in rational arithmetic for a set found in floating point: list(rejected, interval, set, gaps,
# excluded, proofs, complete). The part outside `interval` and each gap get one proof each, for a range
# that is smaller by a margin. If a proof fails, the margin grows. If the model was rejected, one proof
# covers all effects, or two that meet at `meet`. The reported set is [-1, 1] without what was proved,
# so it does not rely on the floating-point results.
.uc_exact_set <- function(region, model, interval, gaps, meet, gap_tol, max_nodes, remaining) {
  excluded <- .uc_no_gaps; proofs <- list(); complete <- TRUE
  margins <- c(0.1, 1, 4 * max(1, 1e-3 / gap_tol) * 4^(0:2)) * gap_tol
  if (gap_tol == 0) margins <- c(0, 4e-3 * 4^(0:2))
  try_range <- function(lo, hi, share) {
    e <- if (remaining() > 0) .uc_region_exclude(region, c(lo, hi), model, max_nodes, remaining() / share)
    if (!isTRUE(e$proved)) return(FALSE)
    excluded <<- rbind(excluded, c(lo, hi), deparse.level = 0L)
    proofs <<- c(proofs, list(e$proof))
    TRUE
  }
  if (anyNA(interval)) {
    if (!try_range(-1, 1, 2)) complete <- all(c(try_range(-1, meet, 2), try_range(meet, 1, 1)))
  } else {
    ranges <- rbind(c(-1, interval[1L]), gaps, c(interval[2L], 1), deparse.level = 0L)
    for (k in seq_len(nrow(ranges))) {
      done <- FALSE
      for (m in margins) {
        lo <- ranges[k, 1L]; hi <- ranges[k, 2L]
        if (k > 1L) lo <- lo + m
        if (k < nrow(ranges)) hi <- hi - m
        if (lo >= hi) { done <- k %in% c(1L, nrow(ranges)); break }   # no effect lies outside [-1, 1]
        done <- try_range(lo, hi, 2 * (nrow(ranges) - k + 1))
        if (done) break
      }
      complete <- complete && done && m <= gap_tol
    }
  }
  # Take the excluded ranges, which are sorted, out of [-1, 1].
  set <- .uc_no_gaps; at <- -1
  for (k in seq_len(nrow(excluded))) {
    if (excluded[k, 1L] > at) set <- rbind(set, c(at, excluded[k, 1L]), deparse.level = 0L)
    at <- max(at, excluded[k, 2L])
  }
  if (at < 1) set <- rbind(set, c(at, 1), deparse.level = 0L)
  n <- nrow(set)
  list(rejected = n == 0L, interval = c(lower = if (n) set[[1L, 1L]] else NA_real_, upper = if (n) set[[n, 2L]] else NA_real_),
       set = set, gaps = if (n > 1L) cbind(lower = set[-n, 2L], upper = set[-1L, 1L]) else .uc_no_gaps,
       excluded = excluded, proofs = proofs, complete = complete)
}

# Bounds for p = phat: list(ends, note). For "uc" the region is a box of half-width 1e-8 around phat.
.uc_plugin_bounds <- function(region, model, max_nodes, time_limit) {
  misfit <- list(ends = c(NA_real_, NA_real_), note = "The observed proportions themselves do not fit the model.")
  phat <- region$phat
  m <- uc_manski_ate_bounds(phat)
  m <- list(ends = unname(c(m$ate_lo, m$ate_hi)), note = NULL)
  if (model == "none") return(m)
  if (model == "iv") {
    b <- uc_balke_pearl_bounds(phat)
    if (any(b$pz <= 0)) return(m)                              # Z is constant and carries no information
    return(if (b$ok) list(ends = c(b$ate_lo, b$ate_hi), note = NULL) else misfit)
  }
  remaining <- .uc_deadline(time_limit)
  region$method <- "box"
  region$g <- unname(c(phat + 1e-8, 1e-8 - phat))
  search <- function(side, time) {
    .uc_region_bracket(region, side, gap_tol = 1e-3, max_nodes = min(max_nodes, 500), time_limit = time)
  }
  lower <- search("lower", remaining() / 2)
  e <- .uc_region_ends(lower, if (lower$status == "no_compatible_law") lower else search("upper", remaining()))
  if (e$status == "model_rejected") return(misfit)
  if (e$status == "unresolved") {
    return(list(ends = misfit$ends, note = "The search did not decide whether the observed proportions fit the model."))
  }
  list(ends = e$interval,
       note = if (!all(e$complete)) "The search for the estimated bounds did not finish; they can be too wide.")
}

#' Confidence set for the average treatment effect
#'
#' Turns the counts of a sample of \eqn{(X, Y, Z)} into a set of effects that
#' contains the true average treatment effect
#' \eqn{P(Y(1) = 1) - P(Y(0) = 1)} with probability at least `level`, if the
#' graph is right. The set can have gaps.
#'
#' The function builds a confidence region for the distribution \eqn{p} of
#' \eqn{(X, Y, Z)} ([uc_confidence_region()]). An effect is in the set if the
#' model allows it for **some** \eqn{p} in the region. So whenever the region
#' contains the true \eqn{p}, the set contains every effect compatible with
#' that \eqn{p}. The confidence level therefore holds for the true effect, the
#' whole identified set and all reported gaps at the same time. Song et al.
#' (2024, Section 6) use this method for the instrumental variable model.
#'
#' @section Assumptions:
#' The counts must come from a **simple random sample**. Do not use this
#' function for clustered, weighted or stratified data: the level does not hold
#' there. With positively correlated observations the set is too small.
#'
#' The level is that of the region. For `region = "lr"` it rests on a numerical
#' search and not on a proof; `"lr_finite"` and `"box"` have a proof. See
#' [uc_confidence_region()].
#'
#' The sets are **conservative**. In simulations with 11 distributions and
#' samples of 50 to 2,000, sets with a nominal level of 95% and the smaller
#' `"lr_chisq"` cut-off contained the whole identified set in about 99.9% of
#' the samples.
#'
#' @section Checking the model:
#' If no distribution in the region fits the graph, the set is empty. This
#' rejects the graph at significance level `1 - level`, and `status` is
#' `"model_rejected"`. The check is weak. A set that is not empty is **no
#' evidence for the graph**, and if the graph is wrong the set can be narrow and
#' wrong.
#'
#' @section Computation:
#' With `exact = FALSE` all results are computed in floating point; they are not
#' proofs. The ends of `interval` are outer bounds from a branch-and-bound
#' search. A search that stops early gives a wider interval, never a narrower
#' one, and `complete` is then `FALSE`.
#'
#' For the `"uc"` model the function looks for gaps on a grid of `grid_n`
#' effects. Neighbouring grid points that are excluded are then tested as one
#' interval, and a gap is reported only if the whole interval is excluded. The
#' ends of a gap are moved outwards until they are within `gap_tol` of an effect
#' in the set. **The grid can miss gaps** that are narrower than its spacing.
#' Missing a gap makes the set larger, which does not affect the confidence
#' level. For `"iv"` the function does not look for gaps. For `"none"` there are
#' none.
#'
#' Most data sets take a few seconds. Samples with a gap take about half a
#' minute to two minutes, and a few hard data sets take longer. Set a
#' `time_limit`, or use `grid_n = 0` if only the interval is needed.
#'
#' @section Proofs:
#' With `exact = TRUE` the function also tries to prove the result in rational
#' arithmetic. The floating-point results only say what to prove. Each proof
#' is about one range of effects outside the set. It shows that **every
#' distribution of the model with an effect in that range has**
#' \eqn{2 n\, KL(\hat p \,\|\, p)}{2 n KL(phat || p)} **above the cut-off**, so
#' that it is not in the region (for `"box"`: that it is outside the box). To do
#' so the proof replaces the likelihood region by a slightly larger one, bounded by
#' tangents with rational coefficients. What is excluded for the larger region
#' is excluded for the region itself.
#'
#' This is a statement about the region with the given counts and the given
#' cut-off (or limits of the box), read as exact binary numbers. It is **not** a
#' statement about the confidence level. In particular, no proof covers the
#' numerical search behind the `"lr"` cut-off, the chi-square approximation
#' behind `"lr_chisq"`, the rounding errors in any computed cut-off or limit, or
#' the assumption of simple random sampling. Nor is it proved that the effects
#' in the set are attained.
#'
#' The proved set is a little larger than the floating-point one, usually by a
#' tenth of `gap_tol` at each end. If a proof does not finish, wider margins are
#' tried. A gap whose proof does not finish is left out. Check the proofs with
#' [uc_check_proof()].
#'
#' @param counts Eight counts in the canonical order, or a `2 x 2 x 2` table, as
#'   in [uc_confidence_region()]. Proportions are not accepted.
#' @param level Confidence level, a number between 0 and 1.
#' @param region Type of confidence region for \eqn{p}; the `method` of
#'   [uc_confidence_region()].
#' @param model `"uc"`: the unrelated confounding graph. `"iv"`: the same graph
#'   without the edge from \eqn{X} to \eqn{Z}, so that \eqn{Z} is an
#'   instrumental variable. `"none"`: no assumptions (Manski's bounds).
#'   All three use the same region, so their sets can be compared.
#' @param grid_n Number of effects tested for gaps, including the two ends. With
#'   fewer than 3 the function does not look for gaps.
#' @param gap_tol Target precision of the ends of the interval and of the gaps.
#'   Values below 0.001 can be out of reach.
#' @param max_nodes Largest number of nodes for each search. There is one search
#'   per end and one per effect or interval tested for gaps.
#' @param time_limit Time limit in seconds for the whole call. It is checked
#'   between linear programs. Results can then depend on the speed of the
#'   computer.
#' @param exact If `TRUE`, also prove the result in rational arithmetic; see
#'   Proofs. This usually takes a few seconds more, with a gap up to about half
#'   a minute, and longer in hard cases. With a `time_limit`, half of the time
#'   is kept for the proofs. `max_nodes` also limits each attempt at a proof.
#' @return A list of class `"uc_ate_confint"` with
#'   * `status`: `"ok"` if some distribution in the region fits the model;
#'     `"model_rejected"` if the search showed that none does; `"unresolved"` if
#'     the search stopped before it could tell;
#'   * `interval`: the smallest and largest effect, as outer bounds; `NA` if the
#'     model is rejected. It is also valid if the search did not finish;
#'   * `set`: a matrix with one row for each piece of the set, that is,
#'     `interval` without the gaps. It has no rows if the model is rejected;
#'   * `gaps`: a matrix with one row for each gap;
#'   * `estimate`: the bounds for the observed proportions, without sampling
#'     error, to within 0.001. They are `NA` if the proportions do not fit the
#'     model. Sampling error alone can cause that, so it does not reject the
#'     model;
#'   * `estimate_note`: a remark on `estimate`, or `NULL`;
#'   * `complete`: `TRUE` if all searches for `interval` and `gaps` finished. An
#'     `"ok"` result can be incomplete;
#'   * `finished`: the same for each part (`lower`, `upper`, `gaps`);
#'   * `grid`: the effects tested for gaps, each `"allowed"`, `"excluded"` or
#'     `"unresolved"`;
#'   * `region`: the confidence region for \eqn{p}, with its cut-off;
#'   * `model`, `level`, `n`, `gap_tol`, `call`;
#'   * `exact`, only with `exact = TRUE`: what was proved. A list with
#'     `rejected` (`TRUE` if the proofs exclude all effects, which rejects the
#'     model), `interval`, `set` and `gaps` (as above, but resting on the proofs
#'     alone), `excluded` (a matrix with one range of effects for each proof),
#'     `proofs` (in the same order, for [uc_check_proof()]) and `complete`
#'     (`TRUE` if the interval and every gap were proved to within `gap_tol` of
#'     the floating-point result, or the rejection was proved). The end points
#'     are exact as binary numbers. An end at -1 or 1 needs no proof.
#' @references
#' Song, Y., Guo, F. R., Chan, K. C. G. and Richardson, T. S. (2024). The
#' categorical instrumental variable model: Characterization, partial
#' identification, and statistical inference. \doi{10.48550/arXiv.2405.09510}
#'
#' Manski, C. F. (1990). Nonparametric bounds on treatment effects. *American
#' Economic Review*, 80, 319--323.
#' @seealso `vignette("confidence-bounds", package = "ucbinary")` for an
#'   introduction with examples; [uc_confidence_region()] for the regions;
#'   [uc_ate_bounds()] for the bounds when \eqn{p} is known
#' @examples
#' counts <- c(72, 2, 18, 8, 8, 18, 2, 72)
#' uc_ate_confint(counts, grid_n = 0)
#' uc_ate_confint(counts, model = "none")$interval
#'
#' # Data that reject the instrumental variable model
#' uc_ate_confint(c(250, 250, 250, 0, 0, 0, 0, 250), model = "iv")
#'
#' \donttest{
#' # A gap: effects around -0.5 are ruled out
#' b <- uc_ate_confint(5000 * c(.01, .01, .44, .04, .04, .44, .01, .01), exact = TRUE)
#' b
#' sapply(b$exact$proofs, function(p) uc_check_proof(p)$valid)
#' }
#' @export
uc_ate_confint <- function(counts, level = 0.95, region = c("lr", "lr_chisq", "lr_finite", "box"),
                           model = c("uc", "iv", "none"), grid_n = 21L, gap_tol = 5e-3,
                           max_nodes = 4000L, time_limit = Inf, exact = FALSE) {
  cl <- match.call()
  region <- match.arg(region); model <- match.arg(model)
  grid_n <- .uc_nonnegative_scalar(grid_n, "grid_n", whole = TRUE)
  gap_tol <- .uc_nonnegative_scalar(gap_tol, "gap_tol")
  max_nodes <- .uc_nonnegative_scalar(max_nodes, "max_nodes", allow_inf = TRUE, whole = TRUE)
  if (!isTRUE(exact) && !isFALSE(exact)) stop("exact must be TRUE or FALSE.")
  all_time <- .uc_deadline(time_limit)
  remaining <- if (exact) .uc_deadline(all_time() / 2) else all_time
  r <- uc_confidence_region(counts, level, region)
  meet <- 0
  if (model == "none") {
    e <- list(status = "ok", interval = .uc_region_manski(r), complete = c(lower = TRUE, upper = TRUE))
  } else {
    search <- function(side, time) {
      .uc_region_bracket(r, side, model, gap_tol = gap_tol, max_nodes = max_nodes, time_limit = time)
    }
    lower <- search("lower", remaining() / 2)
    e <- .uc_region_ends(lower, if (lower$status == "no_compatible_law") lower else upper <- search("upper", remaining()))
    # Two unfinished searches can reject the model because their outer bounds cross.
    if (lower$status != "no_compatible_law" && !anyNA(c(lower$outer, upper$outer))) meet <- (lower$outer + upper$outer) / 2
  }
  rejected <- e$status == "model_rejected"
  plug <- if (rejected) {                                      # phat is in the region
    list(ends = c(NA_real_, NA_real_), note = "The observed proportions themselves do not fit the model.")
  } else .uc_plugin_bounds(r, model, max_nodes, remaining() / 2)
  plug$ends <- pmin(pmax(plug$ends, e$interval[1L]), e$interval[2L])   # only matters for unfinished searches
  s <- list(gaps = .uc_no_gaps, finished = TRUE, grid = data.frame(ate = numeric(0), status = character(0)))
  if (model == "uc" && grid_n > 2 && !rejected) {
    if (length(e$attained) < 2L) s$finished <- FALSE
    else if (e$attained[2L] - e$attained[1L] > gap_tol) {
      s <- .uc_region_gaps(r, e$attained, grid_n, gap_tol, max_nodes, remaining)
    }
  }
  ends <- c("lower", "upper")
  interval <- stats::setNames(e$interval, ends)
  set <- cbind(lower = unname(c(interval[1L], s$gaps[, 2L])), upper = unname(c(s$gaps[, 1L], interval[2L])))
  res <- list(status = e$status, interval = interval, set = if (rejected) .uc_no_gaps else set, gaps = s$gaps,
              estimate = stats::setNames(plug$ends, ends), estimate_note = plug$note,
              complete = e$status != "unresolved" && all(e$complete) && s$finished,
              finished = c(e$complete, gaps = s$finished), grid = s$grid, region = r,
              model = model, level = level, n = r$n, gap_tol = gap_tol, call = cl)
  if (exact) res$exact <- .uc_exact_set(r, model, e$interval, s$gaps, meet, gap_tol, max_nodes, all_time)
  structure(res, class = "uc_ate_confint")
}

#' @describeIn uc_ate_confint Prints a summary in words. The ends of the set are
#'   rounded outwards.
#' @param x A result of `uc_ate_confint()`.
#' @param digits Number of decimals.
#' @param ... Not used.
#' @export
print.uc_ate_confint <- function(x, digits = 3L, ...) {
  out <- function(m, d) {                                      # lower ends down, upper ends up
    u <- 10^d
    m[, 1L] <- floor(round(m[, 1L] * u, 4)) / u
    m[, 2L] <- ceiling(round(m[, 2L] * u, 4)) / u
    m + 0
  }
  k <- nrow(x$set)
  # More decimals if rounding would close a gap.
  closes <- function(m) nrow(m) > 1L && any(out(m, digits)[-nrow(m), 2L] >= out(m, digits)[-1L, 1L])
  while (digits < 8L && (closes(x$set) || (!is.null(x$exact) && closes(x$exact$set)))) digits <- digits + 1L
  num <- function(v) formatC(v, format = "f", digits = digits)
  pieces <- function(m) paste0("[", num(m[, 1L]), ", ", num(m[, 2L]), "]")
  say <- function(...) cat(strwrap(paste0(...), exdent = 2L), sep = "\n")
  pct <- function(p) paste0(format(100 * p, digits = 6), "%")
  model <- c(uc = "the unrelated confounding (UC) graph", iv = "the instrumental variable (IV) model",
             none = "no assumptions")[[x$model]]
  crit <- x$region$critical_value

  say(pct(x$level), " confidence set for the average treatment effect of X on Y")
  say("Model: ", model, ". Sample size: n = ", format(x$n, big.mark = ",", scientific = FALSE), ".")
  say("Region for p: \"", x$region$method, "\"", if (!is.na(crit)) paste(", cut-off", formatC(crit, format = "f", digits = 2)), ".")
  proved <- function() {
    if (is.null(x$exact)) return(invisible())
    if (x$exact$rejected) {
      say("Proved in rational arithmetic: no distribution in the region fits ", model, ".")
    } else if (!length(x$exact$proofs)) {
      say("Nothing was proved in rational arithmetic.")
    } else {
      say("Proved in rational arithmetic: for every distribution in the region that fits ", model, ", the effect is in ",
          paste(pieces(out(x$exact$set, digits)), collapse = " or "), ".")
    }
    if (!x$exact$complete) say("Warning: not everything shown above was proved to within ", format(x$gap_tol), ".")
  }

  cat("\n")
  if (x$status == "model_rejected") {
    say("The set is empty: no distribution in the region fits ", model, ". The data reject it at the ",
        pct(1 - x$level), " level.")
    proved()
    return(invisible(x))
  }
  s <- out(x$set, digits)
  say("Interval: ", pieces(cbind(s[1L, 1L], s[k, 2L])))
  if (k > 1L) {
    say(if (k == 2L) "Gap (effects ruled out): " else "Gaps (effects ruled out): ",
        paste0("between ", num(s[-k, 2L]), " and ", num(s[-1L, 1L]), collapse = "; "))
    say("Confidence set: ", paste(pieces(s), collapse = " or "))
  }
  if (anyNA(x$estimate)) {
    say("Estimated bounds: none. ", x$estimate_note)
  } else {
    say("Estimated bounds, without sampling error: ", pieces(rbind(x$estimate)),
        if (!is.null(x$estimate_note)) paste0(". ", x$estimate_note))
  }
  proved()
  cat("\n")
  if (nrow(x$grid)) {
    say(if (k == 1L) "No gap was found. ", "Gaps were looked for on a grid of ", nrow(x$grid),
        " effects, which can miss ", if (k == 1L) "gaps." else "others.")
  } else if (x$model != "none") say("Gaps were not looked for.")
  if (x$status == "unresolved") {
    say("Warning: the search did not finish. It is not known whether any distribution in the region fits the model. ",
        "The interval is valid, but it can be much too wide.")
  } else if (!x$complete && all(x$finished[1:2])) {
    say("Warning: the search for gaps did not finish. The set is valid, but gaps can be missing or wider than shown.")
  } else if (!x$complete) {
    say("Warning: the search did not finish. The set is valid, but it can be wider than necessary.")
  }
  if (x$model != "none") say("A set that is not empty is no evidence for the model.")
  invisible(x)
}
