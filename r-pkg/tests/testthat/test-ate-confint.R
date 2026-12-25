# Confidence set for the ATE.

pStar <- c(.36, .01, .09, .04, .04, .09, .01, .36)
two_int <- c(.01, .01, .44, .04, .04, .44, .01, .01)
uc_not_iv <- c(.25, .25, .25, 0, 0, 0, 0, .25)
not_uc <- c(0, 0, .40, .05, .05, .50, 0, 0)
ci <- function(p, n, ..., grid_n = 0) uc_ate_confint(round(n * p), ..., grid_n = grid_n)
shown <- function(x, ...) gsub(" +", " ", paste(capture.output(print(x, ...)), collapse = " "))

test_that("intervals match the reference values", {
  ref <- function(x, lo, hi) {
    b <- uc_ate_confint(x, region = "lr_chisq", gap_tol = 1e-3, grid_n = 0)
    expect_s3_class(b, "uc_ate_confint")
    expect_identical(b$status, "ok")
    expect_true(b$complete)
    expect_lte(max(abs(b$interval - c(lo, hi))), 0.002)
    expect_equal(unname(b$set), rbind(unname(b$interval)))
    expect_true(b$interval[[1]] <= b$estimate[[1]] && b$estimate[[2]] <= b$interval[[2]])
  }
  ref(200 * pStar, -0.3185, 0.8910)
  ref(1000 * pStar, -0.2501, 0.8445)
  ref(10000 * pStar, -0.2153, 0.8147)
  ref(c(74, 0, 11514, 0, 34, 12, 2385, 9663), -0.5967, 0.4246)
  skip_on_cran()
  ref(200 * two_int, -0.9477, 0.0925)
  ref(1000 * two_int, -0.8980, 0.0473)
  ref(200 * uc_not_iv, -0.4159, 0.4159)
  ref(1000 * uc_not_iv, -0.2797, 0.2797)
})

test_that("a gap is found only when the sample is large enough", {
  skip_on_cran()
  b <- ci(two_int, 1000, grid_n = 21)
  expect_true(b$complete)
  expect_identical(dim(b$gaps), c(0L, 2L))
  expect_identical(nrow(b$grid), 21L)
  for (m in c("lr", "box")) {
    b <- ci(two_int, 5000, region = m, grid_n = 9, gap_tol = 0.02)
    expect_true(b$complete)
    expect_identical(dim(b$gaps), c(1L, 2L))
    expect_true(b$gaps[1, "lower"] < -.6 && b$gaps[1, "upper"] > (if (m == "lr") -.4 else -.5))   # the box is larger
    expect_equal(unname(b$set), rbind(c(b$interval[[1]], b$gaps[[1]]), c(b$gaps[[2]], b$interval[[2]])))
    # The whole gap is excluded in one query, and there are effects just beyond its ends.
    ask <- function(lo, hi) .uc_region_bracket(b$region, ate_range = c(lo, hi))$status
    expect_identical(ask(b$gaps[[1]], b$gaps[[2]]), "excluded")
    expect_identical(ask(b$gaps[[1]] - 0.021, b$gaps[[1]]), "allowed")
    expect_identical(ask(b$gaps[[2]], b$gaps[[2]] + 0.021), "allowed")
  }
})

# .uc_region_bracket() for a known set: `pieces` has one row for each interval of allowed effects.
# Queries that contain an effect in `hard` are not decided.
fake_bracket <- function(pieces, hard = numeric(0)) {
  function(region, side, ate_range, ...) {
    if (any(hard >= ate_range[1] & hard <= ate_range[2])) return(list(status = "unresolved"))
    lo <- pmax(pieces[, 1], ate_range[1]); hi <- pmin(pieces[, 2], ate_range[2])
    ok <- lo <= hi
    if (!any(ok)) return(list(status = "excluded"))
    list(status = "allowed", inner = if (side == "upper") max(hi[ok]) else min(lo[ok]))
  }
}

test_that("the gap search recovers known gaps", {
  find <- function(pieces, hard = numeric(0), grid_n = 21) {
    local_mocked_bindings(.uc_region_bracket = fake_bracket(pieces, hard))
    .uc_region_gaps(NULL, range(pieces), grid_n, 1e-3, 100, function() Inf)
  }
  check <- function(s, gaps) {
    expect_true(s$finished)
    expect_identical(dim(s$gaps), dim(gaps))
    expect_true(all(abs(s$gaps - gaps) <= 1e-3))
    expect_true(all(s$gaps[, 1] >= gaps[, 1] & s$gaps[, 2] <= gaps[, 2]))
  }
  check(find(rbind(c(-1, .3), c(.3, .8))), matrix(0, 0, 2))
  check(find(rbind(c(-.8, -.61), c(.07, .9))), rbind(c(-.61, .07)))
  # A single effect between grid points splits a run of excluded points.
  check(find(rbind(c(-1, -.6), c(-.33, -.33), c(.2, 1))), rbind(c(-.6, -.33), c(-.33, .2)))
  check(find(rbind(c(-1, -1), c(0, 0), c(.51, .55), c(1, 1))), rbind(c(-1, 0), c(0, .51), c(.55, 1)))
  # Too narrow for the grid
  check(find(rbind(c(-1, .01), c(.09, 1))), matrix(0, 0, 2))
  check(find(rbind(c(-1, -.5), c(.5, 1)), grid_n = 3), rbind(c(-.5, .5)))
  # An undecided effect is never part of a gap.
  for (h in c(0, .03)) {
    s <- find(rbind(c(-1, -.5), c(.5, 1)), hard = h)
    expect_false(s$finished)
    expect_true(all(s$gaps[, 1] >= -.5 & s$gaps[, 2] <= .5 & (s$gaps[, 2] < h | s$gaps[, 1] > h)))
  }
  expect_identical(nrow(find(rbind(c(-1, -.5), c(.5, 1)), hard = 0)$gaps), 2L)
})

test_that("none contains uc, and uc contains iv", {
  for (n in c(200, 1000)) for (m in c("lr", "box")) {
    b <- lapply(c("none", "uc", "iv"), function(k) ci(pStar, n, region = m, model = k))
    for (k in 1:3) expect_true(b[[k]]$status == "ok" && b[[k]]$complete)
    for (k in 1:2) {
      expect_lte(b[[k]]$interval[[1]], b[[k + 1]]$interval[[1]] + 5e-3)
      expect_gte(b[[k]]$interval[[2]], b[[k + 1]]$interval[[2]] - 5e-3)
    }
  }
})

test_that("the models are rejected only when no law is compatible", {
  b <- ci(uc_not_iv, 1000, model = "iv")
  expect_identical(b$status, "model_rejected")
  expect_true(b$complete && all(is.na(b$interval)) && all(is.na(b$estimate)))
  expect_identical(c(nrow(b$set), nrow(b$gaps)), c(0L, 0L))
  expect_match(shown(b), "set is empty.*instrumental variable.*reject it at the 5% level")
  expect_identical(ci(uc_not_iv, 1000, max_nodes = 100)$status, "ok")

  b <- ci(not_uc, 20000)
  expect_identical(b$status, "model_rejected")
  expect_match(shown(b), "unrelated confounding")
  # Too few data: phat does not fit the graph, but other laws in the region do.
  b <- ci(not_uc, 10000)
  expect_identical(b$status, "ok")
  expect_true(all(is.na(b$estimate)))
  expect_match(b$estimate_note, "do not fit")
  expect_match(shown(b), "Estimated bounds: none")
  expect_identical(uc_ate_confint(c(50, 0, 0, 0, 0, 0, 50, 0), region = "box")$status, "model_rejected")
})

test_that("the two searches are combined correctly", {
  side <- function(status, outer = NA_real_, inner = NA_real_, complete = TRUE) {
    list(status = status, outer = outer, inner = inner, complete = complete)
  }
  no <- side("no_compatible_law")
  open <- function(outer) side("unresolved", outer, complete = FALSE)
  both <- function(l, u) .uc_region_ends(l, u)
  e <- both(side("compatible", -.5, -.49), side("compatible", .2, .19, FALSE))
  expect_identical(e[c("status", "interval")], list(status = "ok", interval = c(-.5, .2)))
  expect_identical(e$complete, c(lower = TRUE, upper = FALSE))
  # One side is enough to reject, and so are outer bounds that cross.
  for (e in list(both(no, no), both(no, open(1)), both(open(-1), no), both(open(.4347), open(.4298)))) {
    expect_identical(e$status, "model_rejected")
    expect_true(all(is.na(e$interval)) && all(e$complete))
  }
  e <- both(open(-.3), open(.6))
  expect_identical(e[c("status", "interval")], list(status = "unresolved", interval = c(-.3, .6)))
  expect_false(any(e$complete))
  # A law was found, so the search that denies it is wrong.
  e <- both(side("compatible", -.5, -.49), no)
  expect_identical(e[c("status", "interval")], list(status = "ok", interval = c(-.5, 1)))
  expect_identical(e$complete, c(lower = TRUE, upper = FALSE))
  # Here each attained effect lies beyond the outer bound of the other search.
  e <- both(side("compatible", -.5, -.49), side("compatible", -.7, -.7))
  expect_identical(e[c("status", "interval")], list(status = "ok", interval = c(-1, 1)))
  expect_false(any(e$complete))
  expect_identical(both(no, side("compatible", .5, .49))$interval, c(-1, .5))
})

test_that("a stopped search is unfinished and only wider", {
  full <- ci(two_int, 1000)
  for (k in c(0, 5)) {
    b <- ci(two_int, 1000, max_nodes = k, grid_n = 5)
    expect_false(b$complete || any(b$finished))
    expect_identical(nrow(b$gaps), 0L)
    expect_true(b$interval[[1]] <= full$interval[[1]] + 5e-3 && b$interval[[2]] >= full$interval[[2]] - 5e-3)
    expect_match(shown(b), "Warning: the search did not finish")
  }
  expect_identical(b$status, "ok")
  expect_true("unresolved" %in% b$grid$status)
  # A model that is wrong is not rejected by an unfinished search.
  for (b in list(ci(not_uc, 20000, max_nodes = 0), ci(not_uc, 20000, time_limit = 0))) {
    expect_identical(b$status, "unresolved")
    expect_false(b$complete)
    expect_true(!anyNA(b$interval) && all(is.na(b$estimate)))
    expect_match(shown(b), "not known whether")
  }
  expect_lt(system.time(ci(two_int, 2500, time_limit = 1, grid_n = 21))[["elapsed"]], 5)
})

test_that("without assumptions the interval is the range of Manski's bounds over the region", {
  same <- c(1, 0, 0, 1, 1, 0, 0, 1)
  set.seed(3)
  for (x in list(200 * pStar, c(0, 3, 10, 0, 50, 7, 1, 29), c(9, 0, 0, 0, 4, 0, 0, 2), c(0, 5, 0, 0, 0, 0, 0, 0))) {
    b <- uc_ate_confint(x, region = "box", model = "none")
    r <- b$region
    opt <- function(dir) lpSolve::lp(dir, same, rbind(r$G, 1), c(rep("<=", 16), "="), c(r$g, 1))$objval
    expect_equal(unname(b$interval), c(opt("min") - 1, opt("max")), tolerance = 1e-9)

    b <- uc_ate_confint(x, region = "lr_chisq", model = "none")
    # Each end is attained by a law with LR equal to the cut-off, unless it is a bound of [-1, 1].
    for (q in b$interval + c(1, 0)) if (q > 1e-9 && q < 1 - 1e-9) {
      a <- sum(x[same == 1]) / sum(x)
      part <- function(k, m) if (sum(x[k]) > 0) m * x[k] / sum(x[k]) else rep(m / 4, 4)
      p <- numeric(8); p[same == 1] <- part(same == 1, q); p[same == 0] <- part(same == 0, 1 - q)
      expect_equal(sum(p), 1)
      expect_equal(.uc_lr_stat(x, p), b$region$critical_value, tolerance = 1e-8)
    }
    for (i in 1:200) {
      p <- rgamma(8, x / 2 + .1); p <- p / sum(p)
      if (.uc_region_contains(b$region, p)) {
        expect_true(sum(p * same) - 1 >= b$interval[[1]] - 1e-9 && sum(p * same) <= b$interval[[2]] + 1e-9)
      }
    }
  }
})

test_that("the estimate is the bounds for the observed proportions", {
  for (x in list(c(24, 116, 0, 38, 187, 16, 33, 86), 200 * pStar, c(0, 0, 45, 5, 5, 45, 0, 0))) {
    k <- uc_ate_bounds(x / sum(x), grid_n = 0L, gap_tol = 1e-3)
    e <- uc_ate_confint(x, grid_n = 0)$estimate
    expect_lte(max(abs(e - k$outer)), 2e-3)
  }
  b <- uc_balke_pearl_bounds(pStar)
  expect_equal(unname(ci(pStar, 200, model = "iv")$estimate), c(b$ate_lo, b$ate_hi))
  m <- uc_manski_ate_bounds(pStar)
  expect_equal(unname(ci(pStar, 200, model = "none")$estimate), c(m$ate_lo, m$ate_hi))
  # Z is constant: the instrument says nothing.
  x <- c(10, 20, 30, 40, 0, 0, 0, 0)
  expect_equal(uc_ate_confint(x, model = "iv")$estimate, uc_ate_confint(x, model = "none")$estimate)
})

test_that("every region and level works, and the random number stream is left alone", {
  x <- 200 * pStar
  set.seed(1); before <- .Random.seed
  w <- vapply(c("lr_chisq", "lr", "box", "lr_finite"), function(m) diff(uc_ate_confint(x, region = m, grid_n = 5)$interval), 0)
  expect_identical(.Random.seed, before)
  expect_true(w[1] < w[2] && w[2] < min(w[3:4]))
  expect_message(b <- uc_ate_confint(x, level = 0.8, grid_n = 0), "lr_finite")
  expect_identical(b$region$method, "lr_finite")
  expect_identical(b$level, 0.8)
  a <- array(x, c(2, 2, 2))
  expect_identical(uc_ate_confint(a, model = "none")$interval, uc_ate_confint(x, model = "none")$interval)
  expect_error(uc_ate_confint(pStar), "whole numbers")
  expect_error(uc_ate_confint(x, level = 95), "level")
  expect_error(uc_ate_confint(x, region = "ellipse"))
  expect_error(uc_ate_confint(x, model = "merged"))
  expect_error(uc_ate_confint(x, grid_n = 2.5), "grid_n")
  expect_error(uc_ate_confint(x, gap_tol = -1), "gap_tol")
  expect_error(uc_ate_confint(x, max_nodes = -1), "max_nodes")
  expect_error(uc_ate_confint(x, time_limit = NA), "time_limit")
})

test_that("print describes the set in words", {
  b <- ci(pStar, 1000, model = "none")
  capture.output(v <- withVisible(print(b)))
  expect_false(v$visible)
  expect_identical(v$value, b)
  expect_match(shown(b), "95% confidence set.*no assumptions.*n = 1,000.*cut-off 15\\.[67].*Interval: \\[-0\\.253, 0\\.847\\]")
  expect_false(grepl("Gap|evidence", shown(b)))
  b <- ci(pStar, 1000, grid_n = 3)
  expect_match(shown(b), "No gap was found\\. Gaps were looked for on a grid of 3 effects, which can miss gaps\\.")
  expect_false(grepl("Warning", shown(b)))
  u <- b; u$complete <- FALSE; u$finished[["gaps"]] <- FALSE
  expect_match(shown(u), "Warning: the search for gaps did not finish")
  # Rounding goes outwards and never closes a gap.
  b$interval[] <- c(-.80004, .3); b$gaps <- rbind(c(lower = -.70001, upper = -.40001))
  b$set <- cbind(lower = c(-.80004, -.40001), upper = c(-.70001, .3))
  expect_match(shown(b), "between -0.700 and -0.401 .*\\[-0.801, -0.700\\] or \\[-0.401, 0.300\\]")
  b$gaps[] <- c(-.7004, -.7001); b$set[2:3] <- c(-.7001, -.7004)
  expect_match(shown(b), "\\[-0.8001, -0.7004\\] or \\[-0.7001, 0.3000\\]")
})
