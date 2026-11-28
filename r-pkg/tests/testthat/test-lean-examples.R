test_that("T1: Lean-proved examples", {
  p4545 <- uc_p4545()
  r4545 <- uc_membership_check(p4545)
  expect_uc(r4545$status == "member" && isTRUE(r4545$in_uc), "anti_45_45 is in UC")
  expect_uc(r4545$verification$lp_l_inf_error < 1e-10, "anti_45_45 witness verifies")
  p4050 <- uc_dist(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
  expect_uc(uc_evans_bounds(p4050)$ok, "anti_40_50 passes Evans 4.2")
  expect_uc(uc_membership_check(p4050)$status == "non_member", "anti_40_50 is not in UC")
  p_c1  <- uc_dist(0, 0, 1/4, 1/4, 1/4, 1/4, 0, 0)
  p_c2  <- uc_dist(0, 0, 9/16, 3/16, 1/16, 3/16, 0, 0)
  p_mid <- 0.5 * p_c1 + 0.5 * p_c2
  expect_uc(uc_membership_check(p_c1)$status == "member", "p1 on the anti-diagonal face is in UC")
  expect_uc(uc_membership_check(p_c2)$status == "member", "p2 on the anti-diagonal face is in UC")
  expect_uc(uc_membership_check(p_mid)$status == "non_member", "midpoint is not in UC (non-convexity)")
  expect_uc(uc_certify(p_mid, certificates = FALSE)$status == "non_member", "midpoint refuted by branch-and-bound alone")
  p_k159 <- uc_pk159()
  expect_uc(uc_evans_bounds(p_k159)$ok, "pK159 passes Evans 4.2")
  expect_uc(!uc_k159_poly_check(p_k159)$ok, "pK159 fails uc_k159_poly")
  expect_uc(uc_membership_check(p_k159)$status == "non_member", "pK159 is not in UC")
  p_ok <- uc_dist(0.02, 0, 0.04, 0.025, 0.04, 0.60, 0.275, 0)
  expect_uc(uc_membership_check(p_ok)$status == "member", "p_ok is in UC")
})

test_that("T1: exact rational certificates for the rational Lean witnesses", {
  q <- gmp::as.bigq
  rK <- uc_certify(q(c("1/50", "0", "0", "1/40", "0", "3/5", "71/200", "0")), exact = TRUE)
  r40 <- uc_certify(q(c("0", "0", "2/5", "1/20", "1/20", "1/2", "0", "0")), exact = TRUE)
  expect_uc(rK$status == "non_member" && rK$certificate == "bnb_exact" && rK$distance_lb > 0,
            "pK159 certified non-member in exact arithmetic")
  expect_uc(r40$status == "non_member" && r40$certificate == "bnb_exact" && r40$distance_lb > 0,
            "anti_40_50 certified non-member in exact arithmetic")
  rK_mc <- uc_membership_check(q(c("1/50", "0", "0", "1/40", "0", "3/5", "71/200", "0")), exact = TRUE)
  expect_uc(rK_mc$status == "non_member" && rK_mc$certificate == "bnb_exact" && rK_mc$distance_lb > 0,
            "uc_membership_check preserves bigq input in exact mode")
})

test_that("B2: Evans-failing distributions do not crash in exact mode or Orbit-1-free custom cuts", {
  cuts <- uc_build_cuts()
  p_fail_evans <- uc_dist(0, 0, 0.80, 0.10, 0.05, 0.05, 0, 0)
  expect_uc(!uc_evans_bounds(p_fail_evans)$ok, "p_fail_evans fails Evans 4.2")
  r_fe_ex <- uc_membership_check(p_fail_evans, exact = TRUE)
  expect_uc(r_fe_ex$status == "non_member" && r_fe_ex$certificate == "bnb_exact" && r_fe_ex$distance_lb > 0,
            "uc_membership_check(exact = TRUE) handles Evans-failing p without crashing")
  r_fe_o24 <- uc_membership_check(p_fail_evans, mode = "custom", cut_rows = cuts$rows_orbit24)
  expect_uc(r_fe_o24$status %in% c("passes", "fails"),
            "uc_membership_check(custom, no Orbit 1) handles Evans-failing p without crashing")
  r_fe_ate <- uc_ate_feasible(p_fail_evans, 0, exact = TRUE)
  expect_uc(r_fe_ate$status == "infeasible" && r_fe_ate$certificate == "bnb_exact",
            "uc_ate_feasible(exact = TRUE) handles Evans-failing p without crashing")
})
