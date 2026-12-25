# Proofs in rational arithmetic for confidence sets.

q <- gmp::as.bigq
two_int <- c(.01, .01, .44, .04, .04, .44, .01, .01)
pStar <- c(.36, .01, .09, .04, .04, .09, .01, .36)
uc_not_iv <- c(.25, .25, .25, 0, 0, 0, 0, .25)
valid <- function(proofs) all(vapply(proofs, function(p) uc_check_proof(p)$valid, NA))
residual <- function(r, p) {
  if (r$method == "box") r$n * sum(pmax(p - r$g[1:8], -r$g[9:16] - p, 0)) else .uc_lr_stat(r$counts, p)
}

test_that("the rational logarithm is a lower bound", {
  set.seed(1)
  r <- q(c(runif(50, 0, 3), exp(runif(50, -40, 40)), .75, 1.5, 1, .5, 2)); l <- .uc_log_lower(r)
  expect_lt(max(abs(as.numeric(l) - log(as.numeric(r)))), 1e-13)
  # log(r) + log(1 / r) = 0, so the sum of two lower bounds is at most 0.
  s <- l + .uc_log_lower(1 / r)
  expect_true(all(s <= 0) && all(s > -1 / q(2)^75))
  expect_true(all(.uc_log_lower(q(rep(1, 3))) <= 0))
})

test_that("the rows are lower bounds on the residual of a cell", {
  x <- c(3, 0, 40, 1, 0, 200, 6, 750); n <- sum(x)
  r <- .uc_region_rational(uc_confidence_region(x))
  set.seed(2)
  for (k in 1:8) {
    m <- if (x[k] > 0) runif(10, 1e-4, 1) else rep(NA, 10)
    w <- .uc_residual_rows(r, rep(k, 10), m)
    for (p in runif(20)) {
      f <- if (x[k] > 0) 2 * x[k] * log(x[k] / (n * p)) - 2 * x[k] + 2 * n * p else 2 * n * p
      expect_true(all(f >= as.numeric(w$intercept + w$slope * q(p)) - 1e-9))
    }
    if (x[k] > 0) expect_equal(as.numeric(w$intercept + w$slope * q(m)), 2 * x[k] * log(x[k] / (n * m)) - 2 * x[k] + 2 * n * m, tolerance = 1e-10)
  }
})

test_that("a leaf bound holds for any multipliers", {
  set.seed(3)
  simplex <- function() { v <- rgamma(4, .5); v / sum(v) }
  x <- 200 * pStar
  for (m in c("lr", "box")) for (branch in c("z", "y")) for (model in c("uc", "iv")) {
    region <- uc_confidence_region(x, method = m); r <- .uc_region_rational(region)
    for (it in 1:15) {
      a <- simplex(); b <- simplex()
      if (model == "iv") { a[2:3] <- 0; a <- a / sum(a) }
      p <- .uc_law_from_types(a, b, outer(a, b) * matrix(runif(16), 4))
      v <- if (branch == "z") a else b
      d <- runif(1, 0, .2)
      box <- list(L = pmax(0, v - d * runif(4)), U = pmin(1, v + d * runif(4)))
      rows <- if (m == "box") list(cell = rep(1:8, 2), at = rep(c(1, -1), each = 8)) else list(cell = rep(1:8, 3), at = runif(24, .001, .5))
      prob <- c(list(branch = branch, model = model, index = .uc_mass_index(), cell = rows$cell,
                     ate_range = q(b[3] - b[2] + c(-runif(1, 0, .1), runif(1, 0, .1)))), .uc_residual_rows(r, rows$cell, rows$at))
      use <- sample(length(rows$cell), 8); size <- 10^runif(1, -1, 3)
      leaf <- list(row = use, weight = runif(8), lower = size * runif(16), upper = size * runif(16), ate = size * runif(2))
      expect_true(as.numeric(.uc_leaf_bound(prob, box, leaf)) <= residual(region, p) + 1e-8)
      expect_false(.uc_shares_empty(prob, box))
    }
  }
})

test_that("a box is called empty exactly when it has no shares with an effect in the range", {
  set.seed(4)
  seen <- c(0, 0)
  for (it in 1:300) {
    L <- round(runif(4, 0, .4), 2); U <- pmin(1, L + round(runif(4, 0, .4), 2)); g <- sort(round(runif(2, -.7, .7), 2))
    lp <- function(dir) lpSolve::lp(dir, c(0, -1, 1, 0), rbind(rep(1, 4), diag(4), diag(4)), c("=", rep(">=", 4), rep("<=", 4)), c(1, L, U))
    lo <- lp("min"); hi <- lp("max")
    if (lo$status == 0 && min(abs(c(lo$objval - g, hi$objval - g))) < 1e-6) next
    if (lo$status != 0 && min(abs(c(sum(L), sum(U)) - 1)) < 1e-6) next
    empty <- lo$status != 0 || hi$objval < g[1] || lo$objval > g[2]
    seen <- seen + c(empty, !empty)
    expect_identical(isTRUE(.uc_shares_empty(list(branch = "y", ate_range = q(g)), list(L = L, U = U))), empty)
  }
  expect_true(all(seen > 30))
})

test_that("the range [-0.6, -0.4] is excluded, and tampered proofs are rejected", {
  skip_on_cran()
  r <- uc_confidence_region(round(5000 * two_int))
  e <- .uc_region_exclude(r, q(c("-3/5", "-2/5")))
  expect_true(e$proved)
  k <- uc_check_proof(e$proof)
  expect_true(k$valid && k$residual_lb > k$cutoff && k$cutoff == q(r$critical_value))
  expect_match(k$claim, "UC model with an effect in \\[-0.6, -0.4\\] has 2 n KL.* > 15.6, for the counts 50, 50, 2200")
  expect_true(all(e$proof$ate_range == q(c("-3/5", "-2/5"))) && all(e$proof$region$counts == r$counts))

  bad <- function(f) expect_false(uc_check_proof(f(e$proof))$valid)
  type <- vapply(e$proof$tree, `[[`, "", "type")
  dual <- which(type == "dual"); split <- which(type == "split")
  # Rows
  bad(function(p) { p$rows$intercept[5] <- p$rows$intercept[5] + 1; p })
  bad(function(p) { p$rows$intercept[5] <- p$rows$intercept[5] - 1; p })
  bad(function(p) { p$rows$slope[5] <- p$rows$slope[5] * 2; p })
  bad(function(p) { p$rows$at[5] <- p$rows$at[5] * 1.01; p })
  bad(function(p) { p$rows$at[5] <- NA; p })
  bad(function(p) { p$rows$cell[5] <- p$rows$cell[5] %% 8L + 1L; p })
  bad(function(p) { p$rows <- lapply(p$rows, function(v) v[-1]); p })
  # Tree
  bad(function(p) { p$tree[[dual[3]]] <- NULL; p })
  bad(function(p) { p$tree[[length(p$tree)]] <- NULL; p })
  bad(function(p) { p$tree <- list(); p })
  bad(function(p) { p$tree[[dual[3]]] <- list(type = "empty"); p })
  bad(function(p) { p$tree[[dual[3]]] <- list(type = "open"); p })
  bad(function(p) { p$tree[[1]]$children[1] <- p$tree[[1]]$children[2]; p })
  bad(function(p) { p$tree[[1]]$coordinate <- 5L; p })
  bad(function(p) { p$tree[[split[2]]]$at <- NA; p })
  bad(function(p) { p$tree <- c(p$tree, p$tree[dual[1]]); p })
  bad(function(p) { p$tree[[dual[1]]]$lower[1] <- -1; p })
  bad(function(p) { p$tree[[dual[1]]]$weight[1] <- Inf; p })
  bad(function(p) { p$tree[[dual[1]]]$weight <- 0 * p$tree[[dual[1]]]$weight; p })
  # Claim
  bad(function(p) { p$region$counts[1:2] <- p$region$counts[1:2] + c(1, -1); p })
  bad(function(p) { p$region$counts <- p$region$counts / 2; p })
  bad(function(p) { p$region$counts <- p$region$counts[-1]; p })
  bad(function(p) { p$region$counts <- as.numeric(p$region$counts); p })
  bad(function(p) { p$region$cutoff <- q(40); p })
  bad(function(p) { p$region$method <- "box"; p })
  bad(function(p) { p$ate_range <- q(c("-9/10", "1")); p })
  bad(function(p) { p$ate_range <- rev(p$ate_range); p })
  bad(function(p) { p$model <- "none"; p })
  bad(function(p) { p$branch <- setdiff(c("z", "y"), p$branch); p })
  bad(function(p) { p$version <- 1L; p })
  bad(function(p) { p$version <- 3L; p })
})

test_that("a tampered proof for the box is rejected", {
  r <- uc_confidence_region(1000 * pStar, method = "box")
  p <- .uc_region_exclude(r, c(.87, 1))$proof
  k <- uc_check_proof(p)
  expect_true(k$valid && k$residual_lb > 0)
  expect_match(k$claim, "outside the box")
  bad <- function(f) expect_false(uc_check_proof(f(p))$valid)
  # A row that is twice as steep is not a lower bound, even if it is stated consistently.
  bad(function(p) { p$rows$at <- 2 * p$rows$at; for (v in c("intercept", "slope")) p$rows[[v]] <- 2 * p$rows[[v]]; p })
  bad(function(p) { p$region$upper <- p$region$upper + q("1/10"); p })
  bad(function(p) { p$region$cutoff <- q(-1); p })
})

test_that("forged proofs with fields of the wrong type are rejected", {
  # pStar is a UC law, so no proof may exclude every effect for the counts 1000 * pStar.
  rational <- function(method) .uc_region_rational(uc_confidence_region(1000 * pStar, method = method))
  R <- rational("lr"); B <- rational("box")
  leaf <- function(row = 1, weight = 1) {
    list(type = "dual", row = row, weight = weight, lower = numeric(16), upper = numeric(16), ate = numeric(2))
  }
  bad <- function(region, cell, at, tree) {
    rows <- c(list(cell = cell, at = at), .uc_residual_rows(region, cell, at))
    expect_false(uc_check_proof(list(version = 2L, region = region, model = "uc", ate_range = q(c(-1, 1)),
                                     branch = "z", rows = rows, tree = tree))$valid)
  }
  # TRUE as an index selects everything.
  bad(R, rep(TRUE, 8), rep(1, 8), list(leaf()))
  bad(R, 1:8, rep(1, 8), list(leaf(TRUE)))
  split <- function(children, ...) list(type = "split", coordinate = TRUE, children = children, ...)
  lp <- .uc_residual_lp(uc_confidence_region(1000 * pStar), "z", "uc", c(-1, 1))
  s <- lp$solve(list(L = rep(.2499, 4), U = rep(.2501, 4)), 60L); w <- lp$rows(); empty <- list(type = "empty")
  bad(R, w$cell, w$at, list(split(2:3, at = .2499), empty, split(4:5, at = .2501), lp$leaf(s$dual), empty))
  simplex <- list(type = "simplex"); exact_lp <- list(type = "lp")
  p <- q(c(36, 1, 9, 4, 4, 9, 1, 36)) / 100
  expect_false(uc_check_proof(list(version = 1L, p = p, mode = "full", cut_ids = NULL, ate_range = NULL,
    tree = list(split(2:3), split(4:5), simplex, split(6:7), exact_lp, simplex, exact_lp)))$valid)
  # Negative multipliers in a bigq
  for (v in c("lower", "upper", "ate")) {
    l <- leaf(1, 0); l[[v]] <- q(rep(-1000, length(l[[v]])))
    bad(R, 1, .1, list(l))
  }
  # A box that is not recognised as one, with limits that no law meets
  for (m in list(c(a = "box"), factor("box"))) {
    F <- R; F$method <- m; F$lower <- q(rep(1000, 8)); F$upper <- q(rep(-1000, 8))
    bad(F, 1:8, rep(1, 8), list(leaf(1:8, rep(1, 8))))
  }
  # The label of `at` is -1, but its code is 2.
  bad(B, 1:8, factor(rep("-1", 8), levels = c("x", "-1")), list(leaf(1:8, rep(1, 8))))

  # Compared as text these are 2 and 1, but as an index or a number they are not.
  bad(R, I(c(2 - 1e-15, 1)), c(1e-3, .36), list(leaf(1:2, c(1, 1))))
  bad(B, 1:8, I(rep(1 + 1e-15, 8)), list(leaf(1:8, rep(1, 8))))
  # Two matrices: cell[row] reads (row, column) pairs, so rows of cell 1 are used for every cell.
  bad(R, cbind(rep(1, 8), 1:8), rep(1 / 8, 16), list(leaf(cbind(1:8, 2), rep(1, 16))))
  # A split point as text turns the other limits into text, which become NA and drop out of the bound.
  cut <- c(.9, .9, .97, .9)
  high <- lapply(1:4, function(k) lp$leaf(lp$solve(list(L = replace(numeric(4), k, cut[k]), U = rep(1, 4)), 60L)$dual))
  w <- lp$rows()
  steps <- list(k = c(1:4, 1, 1), at = c(as.list(cut), "1", cut[1]), second = c(high, list(empty), high[1]))
  tree <- list()
  for (i in 1:6) {
    tree[[2 * i - 1]] <- list(type = "split", coordinate = steps$k[i], at = steps$at[[i]], children = 2 * i + 1:0)
    tree[[2 * i]] <- steps$second[[i]]
  }
  l <- leaf(NULL, numeric(0)); l$upper <- rep(1000, 16); tree[[13]] <- l
  bad(R, w$cell, w$at, tree)
  # Version 1, multipliers as a factor
  d <- .uc_bnb_problem(pStar, "full", NULL, NULL, p); n <- nrow(d$Aeq) + nrow(d$G0) + 80L
  one <- list(version = 1L, p = p, mode = "full", cut_ids = NULL, ate_range = NULL, tree = list(list(type = "dual", duals = factor(rep(1, n)))))
  expect_false(uc_check_proof(one)$valid)

  # With an extra class the rows equal the right ones, but their denominators are dropped.
  extra <- function(v, k = c("bigz", "bigq")) { class(v) <- k; v }
  for (z in list(list(R, rep(1 / 8, 8)), list(B, rep(-1, 8)))) {
    f <- list(version = 2L, region = z[[1]], model = "uc", ate_range = q(c(-1, 1)), branch = "z",
              rows = c(list(cell = 1:8, at = z[[2]]), .uc_residual_rows(z[[1]], 1:8, z[[2]])),
              tree = list(leaf(1:8, rep(1, 8))))
    f$rows$intercept <- extra(f$rows$intercept)
    expect_false(uc_check_proof(f)$valid)
  }

  # A claim about the UC model must not be reported as one about every law.
  e <- .uc_region_exclude(uc_confidence_region(1000 * pStar), c(.9, 1))$proof
  expect_true(uc_check_proof(e)$valid)
  x <- e; x$model <- factor("uc", levels = c("a", "b", "uc"))
  expect_false(uc_check_proof(x)$valid)
  for (f in list("model", "branch", c("region", "method"))) {
    x <- e; x[[f]] <- extra(e[[f]], "noquote")
    expect_false(uc_check_proof(x)$valid)
  }
  # In a valid proof, every bigq must have exactly the class bigq.
  e <- .uc_region_exclude(uc_confidence_region(1000 * pStar, method = "box"), c(.95, 1))$proof
  expect_true(uc_check_proof(e)$valid)
  for (f in list(c("region", "counts"), c("region", "cutoff"), c("region", "lower"), c("region", "upper"),
                 "ate_range", c("rows", "intercept"), c("rows", "slope"))) {
    x <- e; x[[f]] <- extra(e[[f]])
    expect_false(uc_check_proof(x)$valid)
  }
})

test_that("version 1 proofs may have names or a matrix shape, but no extra class", {
  p <- q(c(1, 1, 44, 4, 4, 44, 1, 1)) / 100
  range <- q(c(-3, -2)) / 5
  named <- range; names(named) <- c("lo", "hi")
  for (r in list(named, gmp::matrix(range, nrow = 1))) {
    z <- uc_certify(p, exact = TRUE, return_proof = TRUE, ate_range = r)$proof
    expect_false(identical(attributes(z$ate_range), attributes(range)))
    k <- uc_check_proof(z)
    expect_true(k$valid && k$distance_lb > 0)
  }
  for (f in c("p", "ate_range")) {
    x <- z; class(x[[f]]) <- c("bigz", "bigq")
    expect_false(uc_check_proof(x)$valid)
  }
})

test_that("proved sets contain the floating-point ones, up to gap_tol", {
  check <- function(x, ..., gap_tol = 1e-3) {
    b <- uc_ate_confint(x, ..., gap_tol = gap_tol, grid_n = 0, exact = TRUE)
    e <- b$exact
    expect_true(e$complete && !e$rejected && valid(e$proofs))
    wider <- (b$interval - e$interval) * c(1, -1)
    expect_true(all(wider >= 0 & wider <= gap_tol))
    expect_identical(names(e$interval), c("lower", "upper"))
    expect_equal(unname(e$set), rbind(unname(e$interval)))
    expect_true(all(e$excluded == rbind(c(-1, e$interval[[1]]), c(e$interval[[2]], 1))))
    for (i in 1:2) expect_true(all(e$proofs[[i]]$ate_range == q(e$excluded[i, ])))
    b
  }
  for (n in c(200, 1000, 10000)) check(n * pStar, region = "lr_chisq")
  check(c(74, 0, 11514, 0, 34, 12, 2385, 9663), region = "lr_chisq")
  for (m in c("uc", "iv", "none")) for (g in c("lr", "box")) check(1000 * pStar, model = m, region = g)
  skip_on_cran()
  check(1000 * two_int, region = "lr_chisq")
})

txt <- function(x) gsub(" +", " ", paste(capture.output(print(x)), collapse = " "))

test_that("exact = TRUE only adds to the result", {
  f <- function(...) uc_ate_confint(200 * pStar, grid_n = 5, ...)
  b <- f(exact = TRUE); a <- f()
  same <- setdiff(names(a), "call")
  expect_identical(unclass(b)[same], unclass(a)[same])
  expect_identical(setdiff(names(b), names(a)), "exact")
  expect_false(grepl("Proved", txt(a)))
})

test_that("a gap is proved", {
  skip_on_cran()
  b <- uc_ate_confint(round(12000 * c(0, 0, .40, .05, .05, .50, 0, 0)), grid_n = 5, gap_tol = 0.02, exact = TRUE)
  e <- b$exact
  expect_true(e$complete && length(e$proofs) == 3L && valid(e$proofs))
  expect_identical(dim(e$gaps), c(1L, 2L))
  expect_true(all(abs(e$gaps - b$gaps) <= 0.02) && e$gaps[1] >= b$gaps[1] && e$gaps[2] <= b$gaps[2])
  expect_true(e$gaps[1] < -.7 && e$gaps[2] > -.1)
  expect_match(txt(b), "Proved in rational arithmetic: for every distribution in the region that fits the unrelated confounding \\(UC\\) graph, the effect is in \\[-0.*\\] or \\[")
})

test_that("a rejected model is proved, in one piece or in two", {
  b <- uc_ate_confint(1000 * uc_not_iv, model = "iv", exact = TRUE)
  expect_true(b$status == "model_rejected" && b$exact$rejected && b$exact$complete && valid(b$exact$proofs))
  expect_identical(b$exact$excluded, cbind(lower = -1, upper = 1))
  expect_true(all(is.na(b$exact$interval)) && nrow(b$exact$set) == 0L)
  expect_match(txt(b), "Proved in rational arithmetic: no distribution in the region fits")
  exclude <- function(fail) function(region, range, ...) list(proved = !any(vapply(fail, identical, NA, range)), proof = "p")
  set <- function(fail) {
    local_mocked_bindings(.uc_region_exclude = exclude(fail))
    .uc_exact_set(NULL, "uc", c(NA, NA), .uc_no_gaps, .25, 5e-3, 10, function() Inf)
  }
  e <- set(list(c(-1, 1)))
  expect_true(e$rejected && e$complete)
  expect_equal(unname(e$excluded), rbind(c(-1, .25), c(.25, 1)))
  e <- set(list(c(-1, 1), c(.25, 1)))
  expect_false(e$rejected || e$complete)
  expect_identical(e$interval, c(lower = .25, upper = 1))
})

test_that("unfinished proofs are reported as such", {
  fail_for <- function(k) {                                    # the first k attempts fail
    calls <- 0
    local_mocked_bindings(.uc_region_exclude = function(region, range, ...) { calls <<- calls + 1; list(proved = calls > k, proof = "p") })
    .uc_exact_set(NULL, "uc", c(-.5, .5), rbind(c(-.1, .1)), 0, 1e-2, 10, function() Inf)
  }
  e <- fail_for(0)
  expect_true(e$complete)
  expect_equal(unname(e$set), rbind(c(-.501, -.099), c(.099, .501)))
  expect_equal(fail_for(1)$interval, c(lower = -.51, upper = .501))
  expect_true(fail_for(1)$complete)
  e <- fail_for(2)
  expect_false(e$complete)
  expect_equal(e$interval, c(lower = -.54, upper = .501))
  e <- fail_for(Inf)
  expect_false(e$complete || e$rejected)
  expect_identical(e$interval, c(lower = -1, upper = 1))
  expect_identical(nrow(e$gaps), 0L)

  b <- uc_ate_confint(1000 * pStar, grid_n = 0, time_limit = 0, exact = TRUE)
  expect_match(txt(b), "Nothing was proved")
  b$exact$complete <- FALSE
  expect_match(txt(b), "Warning: not everything shown above was proved to within 0.005")
  # An effect that the region allows, and searches that stop early
  r <- uc_confidence_region(1000 * pStar)
  expect_false(.uc_region_exclude(r, c(0, .1), max_nodes = 100)$proved)
  r <- uc_confidence_region(5000 * two_int)
  expect_null(.uc_region_exclude(r, c(-.6, -.4), max_nodes = 5)$proof)
  expect_false(.uc_region_exclude(r, c(-.6, -.4), time_limit = 0)$proved)
  expect_error(uc_ate_confint(200 * pStar, exact = NA), "exact")
})

test_that("wrong answers of the LP solver never give a proof of a false claim", {
  r <- uc_confidence_region(200 * pStar)
  solution <- highs::hi_solver_get_solution
  set.seed(5)
  # The law found is reported to be far outside the region, with arbitrary multipliers.
  local_mocked_bindings(hi_solver_get_solution = function(solver) {
    s <- solution(solver); s$col_value[41:48] <- 100; s$row_dual <- s$row_dual * runif(length(s$row_dual), 0, 3); s
  }, .package = "highs")
  expect_false(.uc_region_exclude(r, c(0, .1), max_nodes = 100)$proved)
  local_mocked_bindings(hi_solver_status = function(solver) 8L, .package = "highs")
  expect_false(.uc_region_exclude(r, c(.95, 1), max_nodes = 20)$proved)
})

test_that("extreme samples work", {
  for (x in list(c(1, 0, 0, 0, 0, 0, 0, 0), c(0, 0, 0, 40, 0, 0, 0, 0), 1e8 * pStar)) {
    b <- uc_ate_confint(x, grid_n = 0, exact = TRUE)
    expect_true(b$exact$complete && valid(b$exact$proofs))
    expect_true(b$exact$interval[[1]] <= b$interval[[1]] && b$exact$interval[[2]] >= b$interval[[2]])
  }
})
