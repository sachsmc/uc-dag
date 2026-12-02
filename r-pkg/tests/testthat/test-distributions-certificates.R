test_that("uc_sample_true guards against zero-sum gamma underflow at small alpha_shape", {
  draws50 <- uc_sample_true(50L, alpha_shape = 1e-3, seed = 8L)
  expect_equal(length(draws50), 50L)
  expect_true(all(vapply(draws50, function(d) {
    all(is.finite(d$p)) && all(d$p >= 0) && abs(sum(d$p) - 1) < 1e-12 &&
      all(is.finite(d$alpha)) && all(d$alpha >= 0) && abs(sum(d$alpha) - 1) < 1e-12 &&
      all(is.finite(d$beta)) && all(d$beta >= 0) && abs(sum(d$beta) - 1) < 1e-12 &&
      is.finite(d$ate)
  }, logical(1))))

  draws100 <- uc_sample_true(100L, alpha_shape = 1e-3, seed = 8L)
  expect_true(all(vapply(draws100, function(d) all(is.finite(d$p)), logical(1))))
  expect_true(all(vapply(draws100, function(d) uc_evans_bounds(d$p)$ok, logical(1))))
  expect_true(all(vapply(draws100, function(d) uc_k159_poly_check(d$p)$ok, logical(1))))
  expect_true(all(vapply(draws100, function(d) uc_antidiag_cross_ratio_check(d$p)$ok, logical(1))))

  for (shape in c(1e-6, 1e-12, 1e-100, 1e-300, 1e6, 1e300)) {
    ds <- uc_sample_true(10L, alpha_shape = shape, seed = 8L)
    expect_true(
      all(vapply(ds, function(d) {
        all(is.finite(d$p)) && all(d$p >= 0) && abs(sum(d$p) - 1) < 1e-12 &&
          all(is.finite(d$alpha)) && abs(sum(d$alpha) - 1) < 1e-12 &&
          all(is.finite(d$beta)) && abs(sum(d$beta) - 1) < 1e-12
      }, logical(1))),
      label = sprintf("finite simplex draws for alpha_shape = %g", shape)
    )
  }

  for (bad_shape in list(0, -0.5, NA_real_, NaN, Inf, c(0.2, 0.2), "0.2")) {
    expect_error(uc_sample_true(1L, alpha_shape = bad_shape), "alpha_shape")
  }
})

test_that("closed-form checks validate p and raise informative errors on invalid inputs", {
  fns <- list(
    uc_evans_bounds = uc_evans_bounds,
    uc_k159_poly_check = uc_k159_poly_check,
    uc_antidiag_cross_ratio_check = uc_antidiag_cross_ratio_check,
    uc_evans_ate_bounds = uc_evans_ate_bounds
  )

  p_nan_all <- rep(NaN, 8L)
  p_nan_one <- c(NaN, rep(1 / 7, 7L))
  p_na <- c(NA_real_, rep(1 / 7, 7L))
  p_inf <- c(Inf, rep(0, 7L))
  p_short <- rep(0.25, 4L)
  p_long <- rep(1 / 9, 9L)
  p_neg <- c(-0.1, 0.3, 0.2, 0.2, 0.1, 0.1, 0.1, 0.1)
  p_sum_hi <- rep(0.2, 8L)
  p_sum_zero <- rep(0, 8L)

  for (nm in names(fns)) {
    fn <- fns[[nm]]
    expect_error(fn(p_nan_all), "finite", info = nm)
    expect_error(fn(p_nan_one), "finite", info = nm)
    expect_error(fn(p_na), "finite", info = nm)
    expect_error(fn(p_inf), "finite", info = nm)
    expect_error(fn(p_short), "length 8", info = nm)
    expect_error(fn(p_long), "length 8", info = nm)
    expect_error(fn(numeric(0)), "length 8", info = nm)
    expect_error(fn(p_neg), "non-negative", info = nm)
    expect_error(fn(p_sum_hi), "sum to 1", info = nm)
    expect_error(fn(p_sum_zero), "sum to 1", info = nm)
    expect_error(fn(NULL), "numeric", info = nm)
    expect_error(fn("invalid"), "numeric", info = nm)
  }

  # Valid rational bigq distributions still work
  q <- gmp::as.bigq(c("0", "0", "9/20", "1/20", "1/20", "9/20", "0", "0"))
  expect_true(uc_evans_bounds(q)$ok)
  expect_true(uc_k159_poly_check(q)$ok)
  expect_true(uc_antidiag_cross_ratio_check(q)$ok)
})

test_that("uc_k159_poly_check and uc_antidiag_cross_ratio_check iterate over all 64 images", {
  # Existing examples
  p_k159 <- uc_pk159()
  rk <- uc_k159_poly_check(p_k159)
  expect_false(rk$ok)
  expect_match(rk$symmetry, "^fx=[01],fy0=[01],fy1=[01],fz0=[01],fz1=[01],sw=[01]$")

  r45 <- uc_antidiag_cross_ratio_check(uc_p4545())
  expect_true(r45$ok)
  expect_null(r45$symmetry)

  p_4050 <- uc_dist(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
  r40 <- uc_antidiag_cross_ratio_check(p_4050)
  expect_false(r40$ok)
  expect_match(r40$symmetry, "^fx=[01],fy0=[01],fy1=[01],fz0=[01],fz1=[01],sw=[01]$")

  # Reference dataset: 33 certified non-members and 619 certified members
  ref <- system.file("extdata", "reference", package = "ucbinary")
  d <- merge(
    read.csv(file.path(ref, "dists.csv"), stringsAsFactors = FALSE),
    read.csv(file.path(ref, "classification.csv"), stringsAsFactors = FALSE),
    by = "name"
  )
  P <- as.matrix(d[, c("p000", "p100", "p010", "p110", "p001", "p101", "p011", "p111")])
  P <- P / rowSums(P)
  nm <- d$status == "non_member"
  mem <- d$status == "member"
  expect_equal(sum(nm), 33L)
  expect_equal(sum(mem), 619L)

  k159_ok <- apply(P, 1L, function(p) uc_k159_poly_check(p)$ok)
  expect_gte(sum(!k159_ok[nm]), 7L)
  expect_equal(sum(!k159_ok[mem]), 0L)

  cr_ok <- apply(P, 1L, function(p) uc_antidiag_cross_ratio_check(p)$ok)
  expect_gte(sum(!cr_ok[nm]), 2L)
  expect_equal(sum(!cr_ok[mem]), 0L)
})
