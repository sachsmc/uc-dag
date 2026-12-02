test_that("uc_idx validates binary inputs and preserves vectorization", {
  expect_identical(uc_idx(0, 0, 0), 1L)
  expect_identical(uc_idx(1, 0, 1), 6L)
  expect_identical(uc_idx(1L, 1L, 1L), 8L)
  expect_identical(uc_idx(c(0, 1), 0, 1), c(5L, 6L))
  expect_identical(uc_idx(0L, c(0L, 1L), c(0L, 1L)), c(1L, 7L))

  expect_error(uc_idx(2, 0, 0), "0, 1")
  expect_error(uc_idx(-1, 0, 0), "0, 1")
  expect_error(uc_idx(0, 2, 0), "0, 1")
  expect_error(uc_idx(0, 0, -1), "0, 1")
  expect_error(uc_idx(0.5, 0, 0), "0, 1")
  expect_error(uc_idx(0, 1.5, 0), "0, 1")
  expect_error(uc_idx(NA, 0, 0), "0, 1")
  expect_error(uc_idx(NA_integer_, 0, 0), "0, 1")
  expect_error(uc_idx(NaN, 0, 0), "0, 1")
  expect_error(uc_idx(Inf, 0, 0), "0, 1")
  expect_error(uc_idx("0", 0, 0), "0, 1")
  expect_error(uc_idx(TRUE, 0, 0), "0, 1")
  expect_error(uc_idx(NULL, 0, 0), "0, 1")
  expect_error(uc_idx(c(0, 2), 0, 0), "0, 1")
})

test_that("p validation rejects malformed distributions across exported functions", {
  p_len7 <- c(0.5, 0.5, 0, 0, 0, 0, 0)
  p_len9 <- rep(1 / 9, 9)
  p_neg <- c(-0.1, 1.1, 0, 0, 0, 0, 0, 0)
  p_badsum <- rep(0.2, 8)
  p_zero <- rep(0, 8)
  p_na <- c(NA, 1, 0, 0, 0, 0, 0, 0)
  p_nan <- c(NaN, 1, 0, 0, 0, 0, 0, 0)
  p_inf <- c(Inf, 0, 0, 0, 0, 0, 0, 0)
  p_chr <- rep("0.125", 8)
  p_lgl <- c(TRUE, rep(FALSE, 7))

  bad_ps <- list(p_len7, p_len9, p_neg, p_badsum, p_zero, p_na, p_nan, p_inf, p_chr, p_lgl, NULL)

  for (bp in bad_ps) {
    expect_error(uc_ate_bounds(bp))
    expect_error(uc_ate_bracket(bp, "upper"))
    expect_error(uc_ate_bracket(bp, "lower"))
    expect_error(uc_ate_gap_certify(bp, -0.5, 0.5))
    expect_error(uc_ate_feasible(bp, 0))
    expect_error(uc_evans_bounds(bp))
    expect_error(uc_evans_ate_bounds(bp))
    expect_error(uc_k159_poly_check(bp))
    expect_error(uc_antidiag_cross_ratio_check(bp))
    expect_error(uc_spp_witness_check(bp))
    expect_error(uc_membership_check(bp))
    expect_error(uc_certify(bp))
    expect_error(uc_exact_st_check(bp, 0.5, 0.5, 0.5, 0.5))
    expect_error(uc_verify_witness(bp, c(0.25, 0.25, 0.25, 0.25), c(0.25, 0.25, 0.25, 0.25)))
  }

  # Specific error message checks for reported failure modes
  expect_error(uc_ate_bounds(p_len7), "length 8")
  expect_error(uc_ate_bracket(p_len7, "upper"), "length 8")
  expect_error(uc_ate_bracket(p_neg, "upper"), "non-negative")
  expect_error(uc_ate_gap_certify(p_badsum, -0.5, 0.5), "sum to 1")
  expect_error(uc_evans_bounds(p_na), "finite")

  # Invalid gmp::bigq distributions (including NA)
  q_len7 <- gmp::as.bigq(c("1/2", "1/2", "0", "0", "0", "0", "0"))
  q_neg <- gmp::as.bigq(c("-1/10", "11/10", "0", "0", "0", "0", "0", "0"))
  q_badsum <- gmp::as.bigq(c("1/2", "1/4", "0", "0", "0", "0", "0", "0"))
  q_na <- gmp::as.bigq(c("NA", "1", "0", "0", "0", "0", "0", "0"))
  for (bq in list(q_len7, q_neg, q_badsum, q_na)) {
    expect_error(uc_ate_bounds(bq), "rational")
    expect_error(uc_ate_bracket(bq, "upper"), "rational")
    expect_error(uc_ate_gap_certify(bq, -0.5, 0.5), "rational")
    expect_error(uc_membership_check(bq), "rational")
    expect_error(uc_certify(bq), "rational")
    expect_error(uc_evans_bounds(bq), "rational")
  }

  # Tiny floating-point rounding noise within tolerance is still accepted
  p_eps <- c(-1e-15, 1 + 1e-15, 0, 0, 0, 0, 0, 0)
  expect_true(uc_evans_bounds(p_eps)$ok)

  # Valid gmp::bigq is accepted by Evans, SPP witness, and ATE gap certification
  q_4545 <- gmp::as.bigq(c("0", "0", "9/20", "1/20", "1/20", "9/20", "0", "0"))
  expect_true(uc_evans_bounds(q_4545)$ok)
  expect_true(uc_spp_witness_check(q_4545)$ok)
  expect_equal(uc_ate_gap_certify(q_4545, -0.6, -0.2)$status, "gap")

  # Scalar argument checks in ATE helpers
  p4545 <- uc_p4545()
  expect_error(uc_ate_feasible(p4545, NA_real_), "delta")
  expect_error(uc_ate_feasible(p4545, c(0, 0.1)), "delta")
  expect_error(uc_ate_gap_certify(p4545, 0.2, -0.2), "lo <= hi")
  expect_error(uc_ate_gap_certify(p4545, NA_real_, 0.2), "finite")
})

test_that("cut_rows validation rejects NA, non-integers, empty, and out-of-range indices", {
  p4545 <- uc_p4545()
  bad_cuts <- list(
    NULL,
    integer(0),
    numeric(0),
    NA,
    NA_integer_,
    c(1L, NA_integer_),
    NaN,
    1.5,
    c(1, 2.5),
    0L,
    -1L,
    205L,
    c(1L, 205L),
    Inf,
    -Inf,
    1e20,
    "1",
    TRUE
  )

  for (bc in bad_cuts) {
    expect_error(uc_membership_check(p4545, mode = "custom", cut_rows = bc))
    expect_error(uc_ate_feasible(p4545, 0, mode = "custom", cut_rows = bc))
    expect_error(uc_certify(p4545, mode = "relaxation", cut_rows = bc))
    if (!is.null(bc)) {
      expect_error(uc_exact_st_check(p4545, 0.5, 0.5, 0.1, 0.9, cut_rows = bc))
      expect_error(uc_verify_witness(p4545, c(0.5, 0, 0, 0.5), c(0, 0.9, 0.1, 0), cut_rows = bc))
    }
  }

  # Specific error message checks
  expect_error(.uc_mode_rows("custom", NA), "NA")
  expect_error(.uc_mode_rows("custom", 1.5), "integer")
  expect_error(.uc_mode_rows("custom", 0), "1\\.\\.204")
  expect_error(.uc_mode_rows("custom", -1), "1\\.\\.204")
  expect_error(.uc_mode_rows("custom", 205), "1\\.\\.204")
  expect_error(.uc_mode_rows("custom", integer(0)), "non-empty")

  # Valid double/unsorted/duplicated cut_rows are normalized cleanly
  mr <- .uc_mode_rows("custom", c(3, 1, 3, 204))
  expect_identical(mr$kind, "relaxation")
  expect_identical(mr$rows, c(1L, 3L, 204L))
})
