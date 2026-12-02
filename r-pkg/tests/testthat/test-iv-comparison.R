test_that("uc_balke_pearl_bounds matches the 16-type binary IV LP", {
  ty <- expand.grid(v0 = 0:1, v1 = 0:1)
  # Build 8 x 16 design matrix for P(Y=y, X=x | Z=z) over (R_X, R_Y) types
  A <- matrix(0, 8L, 16L)
  r <- 0L
  for (z in 0:1) for (x in 0:1) for (y in 0:1) {
    r <- r + 1L
    k <- 0L
    for (j in 1:4) for (i in 1:4) {
      k <- k + 1L
      xx <- c(ty$v0[i], ty$v1[i])[z + 1L]
      yy <- c(ty$v0[j], ty$v1[j])[xx + 1L]
      A[r, k] <- as.numeric(xx == x && yy == y)
    }
  }
  ate_vec <- rep(ty$v1 - ty$v0, each = 4L)

  set.seed(2026)
  max_err <- 0
  for (iter in seq_len(50L)) {
    pz <- runif(1L, 0.2, 0.8)
    w <- rgamma(16L, 0.4)
    w <- w / sum(w)
    p <- numeric(8L)
    k <- 0L
    for (j in 1:4) for (i in 1:4) {
      k <- k + 1L
      for (z in 0:1) {
        xx <- c(ty$v0[i], ty$v1[i])[z + 1L]
        yy <- c(ty$v0[j], ty$v1[j])[xx + 1L]
        p[uc_idx(xx, yy, z)] <- p[uc_idx(xx, yy, z)] + w[k] * if (z == 0L) (1 - pz) else pz
      }
    }
    bp <- uc_balke_pearl_bounds(p)
    expect_true(bp$ok)
    b <- numeric(8L)
    rr <- 0L
    for (z in 0:1) for (x in 0:1) for (y in 0:1) {
      rr <- rr + 1L
      b[rr] <- p[uc_idx(x, y, z)] / if (z == 0L) (1 - pz) else pz
    }
    lo_lp <- lpSolve::lp("min", ate_vec, A, rep("=", 8L), b)$objval
    hi_lp <- lpSolve::lp("max", ate_vec, A, rep("=", 8L), b)$objval
    max_err <- max(max_err, abs(bp$ate_lo - lo_lp), abs(bp$ate_hi - hi_lp))
    # Manski >= BP always holds on IV draws
    mk <- uc_manski_ate_bounds(p)
    expect_lte(mk$ate_lo, bp$ate_lo + 1e-12)
    expect_lte(bp$ate_hi, mk$ate_hi + 1e-12)
  }
  expect_lt(max_err, 1e-11)
})

test_that("Proposition 4 counterexample pStar: interior to IV yet Balke-Pearl excludes true UC ATE 0", {
  # 100 * p*(x,y,z): 000=36, 100=1, 010=9, 110=4, 001=4, 101=9, 011=1, 111=36
  p_star <- uc_dist(0.36, 0.01, 0.09, 0.04, 0.04, 0.09, 0.01, 0.36)
  expect_true(all(p_star > 0))

  iv <- uc_pearl_iv_check(p_star)
  expect_true(iv$ok)
  expect_equal(unname(iv$values), c(0.9, 0.9), tolerance = 1e-12)
  expect_equal(unname(iv$pz), c(0.5, 0.5), tolerance = 1e-12)

  bp <- uc_balke_pearl_bounds(p_star)
  expect_true(bp$ok)
  expect_equal(bp$ate_lo, 11 / 25, tolerance = 1e-12)
  expect_equal(bp$ate_hi, 16 / 25, tolerance = 1e-12)
  expect_gt(bp$ate_lo, 0)

  mk <- uc_manski_ate_bounds(p_star)
  expect_equal(mk$ate_lo, -0.2, tolerance = 1e-12)
  expect_equal(mk$ate_hi, 0.8, tolerance = 1e-12)

  # Under UC, ATE = 0 (and both Manski endpoints -0.2 and 0.8) are feasible
  f0 <- uc_ate_feasible(p_star, 0, seed = 1L)
  expect_identical(f0$status, "feasible")
  flo <- uc_ate_feasible(p_star, -0.2, seed = 1L)
  fhi <- uc_ate_feasible(p_star, 0.8, seed = 1L)
  expect_identical(flo$status, "feasible")
  expect_identical(fhi$status, "feasible")
})

test_that("Strict nesting IV < UC < Merged (Manski) on model and ATE witnesses", {
  # pUCNotIV: in UC, not in IV (Pearl IV inequality at X=1 equals 4/3 > 1)
  p_uc_not_iv <- uc_dist(0.25, 0.25, 0.25, 0, 0, 0, 0, 0.25)
  iv2 <- uc_pearl_iv_check(p_uc_not_iv)
  expect_false(iv2$ok)
  expect_equal(unname(iv2$values), c(2 / 3, 4 / 3), tolerance = 1e-12)
  expect_false(uc_balke_pearl_bounds(p_uc_not_iv)$ok)
  expect_identical(uc_membership_check(p_uc_not_iv)$status, "member")

  # pNotUC: in simplex (merged), not in UC
  p_not_uc <- uc_dist(0.5, 0, 0, 0, 0, 0, 0.5, 0)
  expect_identical(uc_membership_check(p_not_uc)$status, "non_member")

  # anti_45_45: Manski [-0.9, 0.1] strictly wider than UC {-0.8, 0}
  p45 <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
  mk45 <- uc_manski_ate_bounds(p45)
  expect_equal(mk45$ate_lo, -0.9, tolerance = 1e-12)
  expect_equal(mk45$ate_hi, 0.1, tolerance = 1e-12)

  # showcase: strict double inclusion BP subset UC subset Manski
  # p(0,y,z) = 1/8 for all (y,z), p(1,1,0) = 0.3, p(1,0,1) = 0.2
  p_show <- uc_dist(0.125, 0, 0.125, 0.3, 0.125, 0.2, 0.125, 0)
  mk_s <- uc_manski_ate_bounds(p_show)
  ev_s <- uc_evans_ate_bounds(p_show)
  bp_s <- uc_balke_pearl_bounds(p_show)
  expect_true(bp_s$ok)
  expect_equal(c(mk_s$ate_lo, mk_s$ate_hi), c(-0.45, 0.55), tolerance = 1e-12)
  expect_equal(c(ev_s$ate_lo, ev_s$ate_hi), c(-0.25, 0.35), tolerance = 1e-12)
  expect_equal(c(bp_s$ate_lo, bp_s$ate_hi), c(4 / 99, 6 / 99), tolerance = 1e-12)

  # UC brackets strictly sit between BP and Evans/Manski on showcase
  b_lo <- uc_ate_bracket(p_show, "lower", gap_tol = 2e-2, max_nodes = 1500L)
  b_hi <- uc_ate_bracket(p_show, "upper", gap_tol = 2e-2, max_nodes = 1500L)
  expect_gt(b_lo$outer, mk_s$ate_lo + 0.1)
  expect_lt(b_lo$inner, bp_s$ate_lo - 0.05)
  expect_gt(b_hi$inner, bp_s$ate_hi + 0.02)
  expect_lt(b_hi$outer, mk_s$ate_hi - 0.1)
})

test_that("Manski/IV helpers validate p and handle degenerate P(Z=z) = 0", {
  expect_error(uc_manski_ate_bounds(c(0.5, 0.5)), "length 8")
  expect_error(uc_pearl_iv_check(rep(0.2, 8L)), "sum to 1")
  expect_error(uc_balke_pearl_bounds(c(-0.1, 1.1, rep(0, 6L))), "non-negative")

  # Degenerate Z = 0 always
  p_deg <- uc_dist(0.25, 0.25, 0.25, 0.25, 0, 0, 0, 0)
  iv_deg <- uc_pearl_iv_check(p_deg)
  expect_true(is.na(iv_deg$ok))
  bp_deg <- uc_balke_pearl_bounds(p_deg)
  expect_false(bp_deg$ok)
  expect_true(is.na(bp_deg$ate_lo))
})
