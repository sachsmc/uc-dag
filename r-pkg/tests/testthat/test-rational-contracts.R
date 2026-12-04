test_that("Rational compatibility survives cancellation and relabeling", {
  q <- gmp::as.bigq
  # Independent Y(1), Z(1) with zero probabilities r, s. At X=0 both
  # outcomes are zero. Assign X=0 iff (Y(1), Z(1)) = (1, 0).
  make_p <- function(r, s) {
    c((1-r)*s, r*s, q(numeric(3)), r*(1-s), q(0), (1-r)*(1-s))
  }
  cases <- list(make_p(q(1/2 + 2^-30), q(1/2)),
                make_p(q("1/10"), q("4999999999/50000000000")),
                make_p(q("1/10"), q("1/10")),
                make_p(q("1/10"), q(0)),
                make_p(q("1/100000000"), q("1/100000001")))
  for (p in cases) {
    for (g in uc_symmetries_full()[c(1, 19, 38, 64)]) {
      law <- p[order(g$pp)]
      expect_true(uc_evans_bounds(law)$ok)
      expect_true(uc_spp_witness_check(law)$ok)
      expect_true(uc_antidiag_cross_ratio_check(law)$ok)
    }
    expect_false(uc_membership_check(p, max_nodes = 100L)$status == "non_member")
  }
  expect_false(uc_ate_bounds(cases[[1]], exact = TRUE, grid_n = 0L,
                             max_nodes = 20L, time_limit = 0)$status == "non_member")
})

test_that("Exact ATE claims require witnesses for the exact target", {
  q <- gmp::as.bigq
  e <- 2^-36
  p <- c(1, rep(0, 7))
  warm <- list(alpha = c(1, 0, 0, 0), beta = c(1-e, e, 0, 0))
  b <- uc_ate_bracket(p, "lower", exact = TRUE, init_witness = warm)
  expect_equal(b$inner, 0)
  expect_equal(b$inner_approx, -e, tolerance = 0)
  expect_true(b$inner_rational == 0 && b$outer_rational <= 0)
  expect_true(b$complete)

  p <- q(c("0", "0", "9/20", "1/20", "1/20", "9/20", "0", "0"))
  p[3] <- p[3] + q(e)
  p[6] <- p[6] - q(e)
  b <- uc_ate_bounds(p, exact = TRUE, grid_n = 3L, max_nodes = 20L)
  expect_identical(b$status, "non_member")
  expect_identical(b$evidence, "rational_refutation")
  expect_false(b$disconnected)

  atom <- q(c(1, rep(0, 7)))
  exact <- uc_ate_feasible(atom, q("1/10"), exact = TRUE)
  expect_identical(exact$certificate, "rational_witness")
  expect_true(exact$rational_witness$ate == q("1/10"))
  expect_true(all(exact$rational_witness$target == atom))
})

test_that("Exact branch-and-bound certificates replay and bind to the target", {
  q <- gmp::as.bigq
  p <- q(c("0", "0", "2/5", "1/20", "1/20", "1/2", "0", "0"))
  r <- uc_certify(p, exact = TRUE, return_proof = TRUE)
  check <- uc_check_proof(r$proof)
  expect_identical(r$evidence, "rational_refutation")
  expect_true(all(r$exact_target == p))
  expect_true(check$valid && check$distance_lb > 0)
  tampered <- r$proof
  tampered$tree[[1]]$children[1] <- tampered$tree[[1]]$children[2]
  expect_false(uc_check_proof(tampered)$valid)
  tampered <- r$proof
  tampered$p <- q(c(1, rep(0, 7)))
  expect_false(uc_check_proof(tampered)$valid)
})

test_that("A rational full-support law has a verified ATE gap", {
  q <- gmp::as.bigq
  # Independent flips of Y and Z after SCM assignment, each with chance 1/10000.
  p <- q(c(9999, 9999, 89982001, 9998001, 9998001, 89982001, 9999, 9999)) / 200000000
  expect_true(all(p > 0) && sum(p) == 1)
  g <- uc_ate_gap_certify(p, q("-3/5"), q("-1/5"), exact = TRUE,
                          max_nodes = 500L, return_proof = TRUE)
  expect_identical(g$status, "gap")
  expect_true(uc_check_proof(g$certify$proof)$valid)
})

test_that("A shared time budget reaches nested searches", {
  p <- uc_p4545()
  expect_identical(uc_membership_check(p, time_limit = 0)$status, "unknown")
  expect_identical(uc_ate_feasible(p, 0, exact = TRUE, time_limit = 0)$status, "unknown")
  expect_identical(uc_ate_gap_certify(p, -.6, -.2, exact = TRUE, time_limit = 0)$status, "unknown")
  b <- uc_ate_bracket(p, exact = TRUE, time_limit = 0)
  expect_false(b$complete)
  expect_true(is.na(b$outer_exact))
  expect_identical(uc_ate_bounds(p, exact = TRUE, time_limit = 0)$status, "unknown")
  expect_error(uc_certify(p, tol_prune = -1), "tol_prune")
})

test_that("Cut IDs encode their subset pairs and retain legacy numbering", {
  cuts <- uc_build_cuts()
  x0 <- cuts$P[, seq(1, 8, 2)] %*% 2^(0:3)
  x1 <- cuts$P[, seq(2, 8, 2)] %*% 2^(0:3)
  expect_identical(cuts$id, as.integer(1 + 16 * x0 + x1))
  expect_equal(length(unique(cuts$id)), 204L)
  expect_equal(length(unique(cuts$orbit_id)), 24L)
  expect_equal(length(unique(cuts$class_id)), 12L)
  expect_identical(cuts$id[c(1L, 141L, 204L)], c(255L, 58L, 128L))
})

test_that("Exact mode warns once per session about a double input", {
  old <- options(ucbinary.warn_exact_double = NULL)
  warned <- .uc_state$warned_double
  p <- c(1, rep(0, 7))
  .uc_state$warned_double <- FALSE
  expect_warning(uc_certify(p, exact = TRUE, max_nodes = 5L), class = "ucbinary_exact_double")
  expect_no_warning(uc_certify(p, exact = TRUE, max_nodes = 5L))
  .uc_state$warned_double <- FALSE
  expect_no_warning(uc_certify(gmp::as.bigq(p), exact = TRUE, max_nodes = 5L))
  # The default mode can escalate to exact arithmetic internally. That stays silent.
  near <- c(0, 0, 9/20 + 2^-36, 1/20, 1/20, 9/20 - 2^-36, 0, 0)
  expect_no_warning(uc_membership_check(near, n_restarts = 0L, max_nodes = 0L, tol_member = 0))
  expect_false(.uc_state$warned_double)
  # The nesting depth is restored when a call fails.
  .uc_state$warned_double <- TRUE
  expect_error(uc_certify(c(1, 1, rep(0, 6)), exact = TRUE), "sum to 1")
  expect_identical(.uc_state$depth, 0L)
  .uc_state$warned_double <- warned
  options(old)
})
