test_that("uc_verify_witness returns identical field names on success and failure paths", {
  p <- uc_p4545()
  alpha <- c(0.5, 0, 0, 0.5)
  beta <- c(0, 0.9, 0.1, 0)

  ok <- uc_verify_witness(p, alpha = alpha, beta = beta)
  expected_names <- c("cut_violation", "lp_l_inf_error", "p_hat", "q_x0")
  expect_identical(names(ok), expected_names)

  # Failure path 1: non-positive alpha or beta
  fail_alpha <- uc_verify_witness(p, alpha = c(0, 0, 0, 0), beta = beta)
  expect_identical(names(ok), names(fail_alpha))
  expect_identical(fail_alpha$cut_violation, Inf)
  expect_identical(fail_alpha$lp_l_inf_error, Inf)
  expect_null(fail_alpha$p_hat)
  expect_null(fail_alpha$q_x0)

  fail_beta <- uc_verify_witness(p, alpha = alpha, beta = c(-1, 0, 0, 0))
  expect_identical(names(ok), names(fail_beta))
  expect_identical(fail_beta$cut_violation, Inf)
  expect_identical(fail_beta$lp_l_inf_error, Inf)
  expect_null(fail_beta$p_hat)
  expect_null(fail_beta$q_x0)

  # Failure path 2: transport LP returns non-zero status
  fail_lp <- testthat::with_mocked_bindings(
    uc_verify_witness(p, alpha = alpha, beta = beta),
    lp = function(...) list(status = 2L, solution = numeric(17)),
    .package = "lpSolve"
  )
  expect_identical(names(ok), names(fail_lp))
  expect_equal(fail_lp$cut_violation, ok$cut_violation)
  expect_identical(fail_lp$lp_l_inf_error, Inf)
  expect_null(fail_lp$p_hat)
  expect_null(fail_lp$q_x0)
})
