test_that("T9: status semantics", {
  draws <- uc_benchmark_draws()
  g300 <- draws[[300]]
  r300_rel <- uc_membership_check(g300, mode = "relaxation_126")
  expect_uc(r300_rel$status == "passes" && is.null(r300_rel$in_uc),
            "relaxation modes report passes/fails and no in_uc")
  expect_uc(r300_rel$verification$lp_l_inf_error > 1e-3,
            "g300's relaxation witness is not a UC realization")
  expect_uc(uc_membership_check(g300, mode = "evans_only")$status == "passes", "evans_only is a relaxation")
  r300 <- uc_membership_check(g300)
  expect_uc(r300$status == "non_member" && r300$certificate == "bnb" && r300$distance_lb > 0,
            "g300 certified non-member with a distance lower bound")
  expect_uc(is.finite(r300$margin) && r300$margin != -1e-6, "heuristic merit is not floored at -1e-6")
  expect_uc(uc_membership_check(g300, certify = FALSE)$status == "unknown",
            "a failed heuristic search alone gives 'unknown', not 'non_member'")
})

test_that("T8: certificate gating", {
  cuts <- uc_build_cuts()
  p_k159 <- uc_pk159()
  rows_o1_24 <- which(cuts$orbit %in% c(1L, 24L))
  expect_uc(!uc_certificate_allowed("k159", "relaxation", rows_o1_24), "k159 needs Orbits 1 and 7")
  expect_uc(uc_certificate_allowed("k159", "relaxation", cuts$rows_decoupled_104), "k159 allowed with the 104 cuts")
  expect_uc(!uc_certificate_allowed("cross_ratio", "relaxation", cuts$rows_relaxation_126),
            "cross-ratio is valid in full mode only")
  expect_uc(uc_membership_check(p_k159, mode = "custom", cut_rows = rows_o1_24)$status == "passes",
            "pK159 passes the {Orbit 1, Orbit 24} relaxation (k159 must not be applied)")
  # Regression (B3): uc_ate_feasible must not apply Evans ATE bounds when Orbit 1 is absent
  expect_uc(uc_ate_feasible(uc_p4545(), 0.5, mode = "custom", cut_rows = cuts$rows_orbit24)$status == "feasible",
            "uc_ate_feasible gates Evans ATE bounds on Orbit 1 presence")
})

test_that("T6 (fast part): monotone relaxation verdicts along nested cut families", {
  cuts <- uc_build_cuts()
  draws <- uc_benchmark_draws()
  fam <- list(cuts$rows_decoupled_104, which(cuts$orbit %in% c(cuts$decoupled_orbits, 24L)),
              cuts$rows_relaxation_126, seq_len(204))
  for (idx in c(300, 976)) {
    caught <- vapply(fam, function(rows) {
      uc_membership_check(draws[[idx]], mode = "custom", cut_rows = rows, pure = TRUE)$status == "fails"
    }, logical(1))
    expect_uc(all(diff(caught) >= 0), sprintf("g%d: verdicts must be monotone in the cut family", idx))
  }
  # Regression: lp_solve's default scaling once let a 126-cut witness with violation 4.5e-7
  # through; witnesses are now checked a posteriori.
  r754 <- uc_membership_check(draws[[754]], mode = "relaxation_126", pure = TRUE)
  expect_uc(r754$status == "fails", "g754 fails the 126-cut relaxation (as it fails the 106-cut subset)")
})
