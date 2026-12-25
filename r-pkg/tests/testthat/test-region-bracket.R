# Largest and smallest ATE over a confidence region.

laws <- list(pStar = c(.36, .01, .09, .04, .04, .09, .01, .36),
             two_int = c(.01, .01, .44, .04, .04, .44, .01, .01),
             uc_not_iv = c(.25, .25, .25, 0, 0, 0, 0, .25))
region <- function(p, n, ...) uc_confidence_region(round(n * p), ...)
both <- function(r, ...) list(lower = .uc_region_bracket(r, "lower", ...), upper = .uc_region_bracket(r, "upper", ...))
outer_of <- function(b) c(b$lower$outer, b$upper$outer)

# A witness checked from the definition of the model, independently of the package helpers.
check_witness <- function(r, b, iv = FALSE) {
  w <- b$witness
  expect_equal(c(sum(w$alpha), sum(w$beta)), c(1, 1), tolerance = 1e-12)
  expect_true(all(c(w$alpha, w$beta, w$w0) >= 0) && all(w$w0 <= outer(w$alpha, w$beta)))
  if (iv) expect_identical(w$alpha[2:3], c(0, 0))
  resp <- function(type, x) c(0, 1 - x, x, 1)[type]
  p <- array(0, c(2, 2, 2))
  for (i in 1:4) for (j in 1:4) for (x in 0:1) {
    m <- if (x == 0) w$w0[i, j] else w$alpha[i] * w$beta[j] - w$w0[i, j]
    p[x + 1, resp(j, x) + 1, resp(i, x) + 1] <- p[x + 1, resp(j, x) + 1, resp(i, x) + 1] + m
  }
  expect_equal(as.numeric(p), unname(w$law), tolerance = 1e-12)
  k <- r$counts > 0
  if (r$method == "box") expect_lte(max(r$G %*% c(p) - r$g), 1e-8)
  else expect_lte(2 * sum(r$counts[k] * log(r$phat[k] / p[k])), r$critical_value + 1e-7)
  expect_equal(b$inner, w$beta[3] - w$beta[2], tolerance = 1e-12)
}

test_that("bounds match the reference values", {
  ref <- function(x, lo, hi) {
    r <- uc_confidence_region(x, method = "lr_chisq")
    b <- both(r, gap_tol = 1e-3)
    expect_lte(max(abs(outer_of(b) - c(lo, hi))), 0.002)
    for (s in b) {
      expect_true(s$complete)
      expect_identical(s$status, "compatible")
      expect_lte(abs(s$outer - s$inner), 1e-3 + 1e-12)
      check_witness(r, s)
    }
    expect_true(b$lower$outer <= b$lower$inner && b$upper$inner <= b$upper$outer)
  }
  ref(200 * laws$pStar, -0.3185, 0.8910)
  ref(1000 * laws$pStar, -0.2501, 0.8445)
  ref(10000 * laws$pStar, -0.2153, 0.8147)
  ref(c(74, 0, 11514, 0, 34, 12, 2385, 9663), -0.5967, 0.4246)
  skip_on_cran()
  ref(200 * laws$two_int, -0.9477, 0.0925)
  ref(1000 * laws$two_int, -0.8980, 0.0473)
  ref(200 * laws$uc_not_iv, -0.4159, 0.4159)
  ref(1000 * laws$uc_not_iv, -0.2797, 0.2797)
})

test_that("bounds match the lpSolve prototype on random data", {
  # Rows of review/confidence-bounds/assessment/rand1000.csv and rand1000-R.csv, target 0.005.
  X <- rbind(c(401, 30, 58, 480, 8, 8, 0, 15), c(2, 197, 76, 220, 63, 18, 404, 20), c(61, 319, 56, 87, 28, 40, 343, 66))
  ref <- rbind(c(-0.13233, 0.93516), c(-0.74762, 0.36127), c(-0.79933, 0.23262))
  for (k in 1:3) expect_lte(max(abs(outer_of(both(uc_confidence_region(X[k, ], method = "lr_chisq"))) - ref[k, ])), 0.006)
})

test_that("ate_range: a gap is excluded only when the sample is large enough", {
  f <- function(n, ...) .uc_region_bracket(region(laws$two_int, n, method = "lr_chisq"), "upper", ate_range = c(-.6, -.4), ...)
  b <- f(2300)
  expect_identical(b$status, "allowed")
  expect_true(b$complete && b$inner >= -.6 - 1e-9 && b$inner <= -.4 + 1e-9)
  check_witness(region(laws$two_int, 2300, method = "lr_chisq"), b)
  b <- f(2500, max_nodes = 20)
  expect_identical(b$status, "unresolved")
  expect_false(b$complete)
  # A range beyond the outer bound is excluded; one around an attained effect is allowed.
  r <- region(laws$pStar, 1000)
  u <- .uc_region_bracket(r, "upper")
  expect_identical(.uc_region_bracket(r, ate_range = c(u$outer + 1e-3, 1))$status, "excluded")
  expect_identical(.uc_region_bracket(r, ate_range = c(0, 0))$status, "allowed")
  for (bad in list(1, c(.2, .1), c(NA, 1), c(0, Inf), c("0", "1"))) expect_error(.uc_region_bracket(r, ate_range = bad), "ate_range")
  skip_on_cran()
  b <- f(2500)
  expect_identical(b$status, "excluded")
  expect_true(b$complete && is.na(b$outer) && is.na(b$inner) && is.null(b$witness))
})

test_that("a region without a compatible law is reported as such, for both sides and all regions", {
  for (m in c("lr", "lr_chisq", "lr_finite", "box")) for (b in both(uc_confidence_region(c(50, 0, 0, 0, 0, 0, 50, 0), method = m))) {
    expect_identical(b$status, "no_compatible_law")
    expect_identical(c(b$outer, b$inner), c(NA_real_, NA_real_))
    expect_true(b$complete && is.null(b$witness))
  }
  for (p in list(laws$pStar, c(0, 0, .45, .05, .05, .45, 0, 0))) {
    expect_identical(.uc_region_bracket(region(p, 100), "upper")$status, "compatible")
  }
})

test_that("a tiny region gives the bounds for known p", {
  r <- uc_confidence_region(1e8 * laws$pStar, method = "lr_chisq")
  known <- c(uc_ate_bracket(laws$pStar, "lower")$outer, uc_ate_bracket(laws$pStar, "upper")$outer)
  b <- both(r, gap_tol = 1e-3)
  expect_lte(max(abs(outer_of(b) - known)), 0.002)
  check_witness(r, b$upper)
  bp <- uc_balke_pearl_bounds(laws$pStar)
  b <- both(r, model = "iv", gap_tol = 1e-3)
  expect_lte(max(abs(outer_of(b) - c(bp$ate_lo, bp$ate_hi))), 0.002)
  check_witness(r, b$lower, iv = TRUE)
})

test_that("iv lies inside uc and can be rejected when uc is not", {
  r <- region(laws$pStar, 200)
  uc <- outer_of(both(r)); iv <- both(r, model = "iv")
  expect_gte(iv$lower$outer, uc[1] - 5e-3)
  expect_lte(iv$upper$outer, uc[2] + 5e-3)
  for (b in iv) check_witness(r, b, iv = TRUE)
  r <- region(laws$uc_not_iv, 1000)
  expect_identical(.uc_region_bracket(r, "upper", "iv")$status, "no_compatible_law")
  expect_identical(.uc_region_bracket(r, "upper", max_nodes = 50)$status, "compatible")
})

test_that("bounds widen with the level, and every region works", {
  for (x in list(200 * laws$pStar, c(0, 3, 10, 0, 50, 7, 1, 29))) {
    b <- lapply(c(.80, .95, .99), function(l) outer_of(both(uc_confidence_region(x, l, "lr_chisq"))))
    for (k in 1:2) {
      expect_lte(b[[k + 1]][1], b[[k]][1] + 5e-3)
      expect_gte(b[[k + 1]][2], b[[k]][2] - 5e-3)
    }
    for (m in c("lr", "lr_finite", "box")) {
      r <- uc_confidence_region(x, method = m)
      for (s in both(r)) { expect_true(s$complete); check_witness(r, s) }
    }
  }
  # One observation; one non-zero cell
  for (x in list(c(1, 0, 0, 0, 0, 0, 0, 0), c(0, 0, 0, 40, 0, 0, 0, 0))) {
    r <- uc_confidence_region(x, method = "lr_chisq")
    for (s in both(r)) { expect_true(s$complete); check_witness(r, s) }
  }
})

test_that("the outer bound covers effects found by the solver for known p", {
  set.seed(11)
  for (d in uc_sample_true(6L, alpha_shape = 0.5, seed = 5L)) {
    r <- uc_confidence_region(rmultinom(1, 500, d$p)[, 1])
    if (!.uc_region_contains(r, d$p)) next
    b <- both(r)
    for (side in c("lower", "upper")) {
      e <- uc_ate_bracket(d$p, side, gap_tol = 1e-3, max_nodes = 500L)$inner
      if (!is.na(e)) expect_true(e >= b$lower$outer - 1e-7 && e <= b$upper$outer + 1e-7)
    }
  }
})

test_that("a stopped search is unfinished and only wider", {
  r <- region(laws$two_int, 1000, method = "lr_chisq")
  full <- .uc_region_bracket(r, "upper")
  last <- 1
  for (k in c(0, 2, 8)) {
    b <- .uc_region_bracket(r, "upper", max_nodes = k)
    expect_false(b$complete)
    expect_lte(b$nodes, k)
    expect_true(b$outer >= full$inner && b$outer <= last)
    last <- b$outer
  }
  b <- .uc_region_bracket(r, "upper", time_limit = 0)
  expect_identical(b[c("status", "outer", "inner", "complete")], list(status = "unresolved", outer = 1, inner = NA_real_, complete = FALSE))
  expect_error(.uc_region_bracket(r, gap_tol = -1), "gap_tol")
  expect_error(.uc_region_bracket(laws$pStar), "uc_confidence_region")
})

test_that("an LP failure never discards a node", {
  r <- region(laws$pStar, 200, method = "lr_chisq")
  full <- both(r)
  reject <- uc_confidence_region(c(50, 0, 0, 0, 0, 0, 50, 0))
  status <- highs::hi_solver_status
  # Every LP fails (4 is HiGHS's code for a solver error, 9 "unbounded or infeasible").
  for (code in c(4L, 9L)) {
    local_mocked_bindings(hi_solver_status = function(solver) code, .package = "highs")
    for (x in list(r, reject)) {
      b <- .uc_region_bracket(x, "upper", max_nodes = 30)
      expect_identical(b[c("status", "outer", "complete")], list(status = "unresolved", outer = 1, complete = FALSE))
      expect_gt(b$lp_failures, 0)
    }
  }
  # Half of the calls fail, so that a quarter of the LPs fail twice.
  set.seed(4)
  local_mocked_bindings(hi_solver_status = function(solver) if (runif(1) < .5) 4L else status(solver), .package = "highs")
  for (i in 1:5) {
    b <- both(r, max_nodes = 100)
    expect_gt(b$lower$lp_failures + b$upper$lp_failures, 0)
    expect_true(b$lower$outer <= full$lower$inner && b$upper$outer >= full$upper$inner)
    expect_false(.uc_region_bracket(r, "upper", max_nodes = 100)$status == "no_compatible_law")
  }
})

test_that("a wrong infeasible answer that contradicts an attained effect is not trusted", {
  r <- region(laws$pStar, 200, method = "lr_chisq")
  status <- highs::hi_solver_status
  calls <- 0
  # From the 40th LP on, every LP is reported infeasible.
  local_mocked_bindings(hi_solver_status = function(solver) { calls <<- calls + 1; if (calls > 40) 8L else status(solver) }, .package = "highs")
  b <- .uc_region_bracket(r, "lower", gap_tol = 1e-6)
  expect_false(is.na(b$inner))
  expect_identical(b$status, "compatible")
  expect_false(b$complete)
  expect_identical(b$outer, -1)
})

test_that("the solver works after HiGHS has started its own thread pool", {
  r <- region(laws$pStar, 200)
  a <- .uc_region_bracket(r, "upper")
  highs::hi_reset_global_scheduler(TRUE)
  on.exit(highs::hi_reset_global_scheduler(TRUE))
  highs::highs_solve(L = 1, lower = 0, upper = 1, A = matrix(1), lhs = 0, rhs = 1, control = highs::highs_control(threads = 2L))
  expect_identical(.uc_region_bracket(r, "upper"), a)
})
