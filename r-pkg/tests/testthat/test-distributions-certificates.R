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
  expect_true(all(vapply(draws100, function(d) uc_spp_witness_check(d$p)$ok, logical(1))))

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
    uc_spp_witness_check = uc_spp_witness_check,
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
  expect_true(uc_spp_witness_check(q)$ok)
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

test_that("uc_spp_witness_check validates reference members, g664, quantum points, and Lemma 1", {
  sym_re <- "^fx=[01],fy0=[01],fy1=[01],fz0=[01],fz1=[01],sw=[01]$"

  # 1. No rejection of any reference member (619 dists.csv members + 26 boundary members)
  ref <- system.file("extdata", "reference", package = "ucbinary")
  d <- merge(
    read.csv(file.path(ref, "dists.csv"), stringsAsFactors = FALSE),
    read.csv(file.path(ref, "classification.csv"), stringsAsFactors = FALSE),
    by = "name"
  )
  P <- as.matrix(d[, c("p000", "p100", "p010", "p110", "p001", "p101", "p011", "p111")])
  P <- P / rowSums(P)
  mem <- d$status == "member"
  expect_equal(sum(mem), 619L)
  spp_mem <- apply(P[mem, , drop = FALSE], 1L, uc_spp_witness_check)
  expect_true(all(vapply(spp_mem, `[[`, logical(1), "ok")))
  expect_true(all(vapply(spp_mem, function(r) is.null(r$symmetry), logical(1))))
  expect_true(all(vapply(spp_mem, function(r) is.finite(r$value) && r$value >= -1e-12, logical(1))))

  bm <- read.csv(file.path(ref, "boundary_members.csv"), stringsAsFactors = FALSE)
  Pb <- as.matrix(bm[, paste0("c", 0:7)])
  Pb <- Pb / rowSums(Pb)
  expect_equal(nrow(Pb), 26L)
  spp_bm <- apply(Pb, 1L, uc_spp_witness_check)
  expect_true(all(vapply(spp_bm, `[[`, logical(1), "ok")))

  # 2. g664 is refuted with certificate "spp_w"
  draws <- uc_benchmark_draws()
  g664 <- draws[[664]]
  expect_true(uc_evans_bounds(g664)$ok)
  expect_true(uc_k159_poly_check(g664)$ok)
  expect_true(uc_antidiag_cross_ratio_check(g664)$ok)
  w664 <- uc_spp_witness_check(g664)
  expect_false(w664$ok)
  expect_true(is.finite(w664$value) && w664$value < -1e-12)
  expect_match(w664$symmetry, sym_re)

  m664 <- uc_membership_check(g664)
  expect_identical(m664$status, "non_member")
  expect_false(m664$in_uc)
  expect_identical(m664$certificate, "spp_w")
  expect_identical(m664$stage, paste0("spp_witness:", w664$symmetry))

  c664 <- uc_certify(g664)
  expect_identical(c664$status, "non_member")
  expect_identical(c664$certificate, "spp_w")

  # 3. Quantum point at phi1=phi2=45 deg, chi=0, theta=30 deg (17 digits) is refuted
  p_q30 <- uc_dist(
    0.1166265877365274, 0.25,
    0.0083734122634725756, 0.062499999999999944,
    0.0083734122634725756, 0.18750000000000011,
    0.1166265877365274, 0.25
  )
  expect_true(uc_evans_bounds(p_q30)$ok)
  expect_true(uc_k159_poly_check(p_q30)$ok)
  expect_true(uc_antidiag_cross_ratio_check(p_q30)$ok)
  w_q30 <- uc_spp_witness_check(p_q30)
  expect_false(w_q30$ok)
  expect_true(is.finite(w_q30$value) && w_q30$value < -1e-12)
  expect_match(w_q30$symmetry, sym_re)

  m_q30 <- uc_membership_check(p_q30)
  expect_identical(m_q30$status, "non_member")
  expect_identical(m_q30$certificate, "spp_w")
  expect_identical(m_q30$stage, paste0("spp_witness:", w_q30$symmetry))

  # 4. Quantum point at theta=39.8 deg (17 digits) is not refuted by W
  p_q398 <- uc_dist(
    0.1239732169258366, 0.25,
    0.0010267830741633776, 0.10243510684367996,
    0.0010267830741633776, 0.14756489315632007,
    0.1239732169258366, 0.25
  )
  w_q398 <- uc_spp_witness_check(p_q398)
  expect_true(w_q398$ok)
  expect_gt(w_q398$value, 0)
  expect_null(w_q398$symmetry)
  m_q398 <- uc_membership_check(p_q398)
  expect_identical(m_q398$status, "member")

  # 5. Standalone Lemma 1 violation (discriminant R^2 - 4*p5*p8 < -tol) returns ok = FALSE
  p_lem1 <- uc_dist(0.2, 0.4, 0, 0, 0, 0, 0, 0.4)
  w_lem1 <- uc_spp_witness_check(p_lem1)
  expect_false(w_lem1$ok)
  expect_identical(w_lem1$value, -Inf)
  expect_match(w_lem1$symmetry, sym_re)
})
