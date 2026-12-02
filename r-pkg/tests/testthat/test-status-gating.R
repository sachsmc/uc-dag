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
  expect_uc(!uc_certificate_allowed("spp_w", "relaxation", cuts$rows_relaxation_126),
            "spp_w is valid in full mode only")
  expect_uc(!uc_certificate_allowed("spp_w", "relaxation", seq_len(204)),
            "spp_w is disallowed in relaxation mode even with all 204 cuts")
  expect_uc(uc_certificate_allowed("spp_w", "full"),
            "spp_w is allowed in full mode")
  expect_uc(uc_membership_check(p_k159, mode = "custom", cut_rows = rows_o1_24)$status == "passes",
            "pK159 passes the {Orbit 1, Orbit 24} relaxation (k159 must not be applied)")
  # Regression (B3): uc_ate_feasible must not apply Evans ATE bounds when Orbit 1 is absent
  expect_uc(uc_ate_feasible(uc_p4545(), 0.5, mode = "custom", cut_rows = cuts$rows_orbit24)$status == "feasible",
            "uc_ate_feasible gates Evans ATE bounds on Orbit 1 presence")

  # spp_w gating: disallowed in relaxation modes, disabled by pure = TRUE and exact = TRUE
  g664 <- uc_benchmark_draws()[[664]]
  expect_uc(!identical(uc_membership_check(g664, mode = "decoupled_104", certify = FALSE)$certificate, "spp_w"),
            "spp_w is not used in decoupled_104 relaxation mode")
  expect_uc(!identical(uc_membership_check(g664, mode = "relaxation_126", certify = FALSE)$certificate, "spp_w"),
            "spp_w is not used in relaxation_126 mode")
  expect_uc(uc_membership_check(g664, mode = "custom", cut_rows = cuts$rows_evans)$status == "passes",
            "g664 passes evans_only without spp_w")
  r_pure <- uc_membership_check(g664, pure = TRUE)
  expect_uc(r_pure$status == "non_member" && r_pure$certificate == "bnb",
            "pure = TRUE disables spp_w on g664 (settled by branch-and-bound)")
  r_ate_spp <- uc_ate_feasible(g664, 0, certify = FALSE)
  expect_uc(r_ate_spp$status == "infeasible" && identical(r_ate_spp$certificate, "spp_w"),
            "uc_ate_feasible applies spp_w in full mode when pure = FALSE")
  r_ate_pure <- uc_ate_feasible(g664, 0, pure = TRUE, certify = FALSE)
  expect_uc(r_ate_pure$status == "unknown" && !identical(r_ate_pure$certificate, "spp_w"),
            "pure = TRUE disables spp_w in uc_ate_feasible")
})

test_that("H2: partial-orbit certificate gating requires full orbit containment", {
  cuts <- uc_build_cuts()
  p_k159 <- uc_pk159()
  p_fail_evans <- uc_dist(0, 0, 0.80, 0.10, 0.05, 0.05, 0, 0)
  cr2 <- c(cuts$rows_evans[1], cuts$rows_orbit7[1])
  rows_o1_o7 <- c(cuts$rows_evans, cuts$rows_orbit7)

  # uc_certificate_allowed(): partial vs complete orbits
  expect_uc(!uc_certificate_allowed("evans", "relaxation", cuts$rows_evans[1]),
            "evans disallowed for a single Orbit 1 cut")
  expect_uc(!uc_certificate_allowed("evans", "relaxation", cuts$rows_evans[-1]),
            "evans disallowed when any Orbit 1 cut is missing")
  expect_uc(uc_certificate_allowed("evans", "relaxation", cuts$rows_evans),
            "evans allowed when all 8 Orbit 1 cuts are present")

  expect_uc(!uc_certificate_allowed("k159", "relaxation", cr2),
            "k159 disallowed for partial Orbit 1 + partial Orbit 7")
  expect_uc(!uc_certificate_allowed("k159", "relaxation", c(cuts$rows_evans, cuts$rows_orbit7[1])),
            "k159 disallowed when Orbit 7 is incomplete")
  expect_uc(!uc_certificate_allowed("k159", "relaxation", c(cuts$rows_evans[1], cuts$rows_orbit7)),
            "k159 disallowed when Orbit 1 is incomplete")
  expect_uc(uc_certificate_allowed("k159", "relaxation", rows_o1_o7),
            "k159 allowed when all Orbit 1 and Orbit 7 cuts are present")
  expect_uc(!uc_certificate_allowed("cross_ratio", "relaxation", rows_o1_o7),
            "cross_ratio disallowed in relaxation mode")

  # uc_membership_check(): partial subsets must not trigger full-orbit refutations
  expect_uc(uc_membership_check(p_k159, mode = "custom", cut_rows = cr2)$status == "passes",
            "pK passes partial Orbit 1+7 subset cr2 without false k159 refutation")
  expect_uc(uc_membership_check(p_fail_evans, mode = "custom", cut_rows = cuts$rows_evans[1])$status == "passes",
            "Evans-failing p passes single Orbit 1 cut without false Evans refutation")
  r_ev_full <- uc_membership_check(p_fail_evans, mode = "custom", cut_rows = cuts$rows_evans)
  expect_uc(r_ev_full$status == "fails" && identical(r_ev_full$certificate, "evans"),
            "Evans-failing p is refuted by evans when all 8 Orbit 1 cuts are present")
  r_k159_full <- uc_membership_check(p_k159, mode = "custom", cut_rows = rows_o1_o7)
  expect_uc(r_k159_full$status == "fails" && identical(r_k159_full$certificate, "k159"),
            "pK is refuted by k159 when all Orbit 1 and Orbit 7 cuts are present")

  # uc_ate_feasible(): partial subsets must not trigger Evans ATE or k159 refutations
  expect_uc(uc_ate_feasible(uc_p4545(), 0.5, mode = "custom", cut_rows = cuts$rows_evans[1])$status == "feasible",
            "uc_ate_feasible does not apply Evans ATE bounds on a partial Orbit 1 subset")
  expect_uc(uc_ate_feasible(p_fail_evans, 0, mode = "custom", cut_rows = cuts$rows_evans[1])$status == "feasible",
            "uc_ate_feasible does not apply Evans 4.2 on a partial Orbit 1 subset")
  expect_uc(uc_ate_feasible(p_k159, 0, mode = "custom", cut_rows = cr2)$status == "feasible",
            "uc_ate_feasible does not apply k159 on partial Orbit 1+7 subset cr2")
  r_ate_k159 <- uc_ate_feasible(p_k159, 0, mode = "custom", cut_rows = rows_o1_o7)
  expect_uc(r_ate_k159$status == "infeasible" && identical(r_ate_k159$certificate, "k159"),
            "uc_ate_feasible applies k159 when all Orbit 1 and Orbit 7 cuts are present")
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
