test_that("T5: ATE bounds and the certified gap of anti_45_45", {
  p4545 <- uc_p4545()
  ate_4545 <- uc_ate_bounds(p4545)
  expect_uc(max(abs(ate_4545$evans_bounds - c(-0.8, 0))) < 1e-9, "p4545 Evans ATE bounds are [-0.8, 0]")
  expect_uc(max(abs(ate_4545$inner - c(-0.8, 0))) < 1e-6, "p4545 UC ATE extremes are -0.8 and 0")
  expect_uc(isTRUE(ate_4545$complete) && identical(ate_4545$bracket_complete, c(lower = TRUE, upper = TRUE)),
            "p4545 ATE brackets both converge")
  expect_uc(ate_4545$disconnected, "p4545 identified set is disconnected")
  expect_uc(any(vapply(ate_4545$certified_gaps, function(g) g[1] <= -0.79 && g[2] >= -0.01, logical(1))),
            "p4545 has a certified gap containing [-0.79, -0.01]")
  expect_uc(uc_ate_feasible(p4545, -0.40)$status == "infeasible", "delta = -0.40 is infeasible on p4545")
  expect_uc(uc_ate_feasible(p4545, -0.80)$status == "feasible" && uc_ate_feasible(p4545, 0)$status == "feasible",
            "the endpoints -0.80 and 0 are feasible on p4545")
})

test_that("T5: ATE brackets match the reference", {
  td <- uc_sample_true(15L, alpha_shape = 0.3, seed = 7L)
  b12 <- uc_ate_bracket(td[[12]]$p, "upper")
  expect_uc(abs(b12$inner - 0.6350) < 2e-4 && b12$outer >= b12$inner && b12$outer - b12$inner <= 2e-4,
            "draw 12 upper ATE bracket matches the reference [0.6349, 0.6351]")
  b3 <- uc_ate_bracket(td[[3]]$p, "lower")
  expect_uc(abs(b3$inner - (-0.0801)) < 2e-4, "draw 3 lower ATE bound matches the reference")
  expect_uc(b3$inner > uc_evans_ate_bounds(td[[3]]$p)$ate_lo + 0.05, "draw 3 is strictly tighter than Evans")
  # Regression (B1): uc_ate_bracket outer bound must remain valid even when queue empties via gap_tol pruning
  for (cs in list(list(3L, "upper"), list(6L, "upper"), list(11L, "lower"))) {
    bc <- uc_ate_bracket(td[[cs[[1]]]]$p, cs[[2]], gap_tol = 1e-2)
    bf <- uc_ate_bracket(td[[cs[[1]]]]$p, cs[[2]], gap_tol = 1e-4)
    if (cs[[2]] == "upper") {
      expect_uc(bc$outer >= bf$inner - 1e-9 && bc$outer <= bc$inner + 1e-2 + 1e-9,
                sprintf("draw %d upper coarse outer bound contains finer witness", cs[[1]]))
    } else {
      expect_uc(bc$outer <= bf$inner + 1e-9 && bc$outer >= bc$inner - 1e-2 - 1e-9,
                sprintf("draw %d lower coarse outer bound contains finer witness", cs[[1]]))
    }
  }
})

test_that("H1: uc_ate_bracket returns NA_real_ without witness and uc_ate_bounds warns on non-convergence", {
  p2 <- c(0.25, 0, 0, 0.25, 0, 0.25, 0, 0.25)

  b_up <- uc_ate_bracket(p2, "upper", max_nodes = 50L)
  expect_identical(b_up$inner, NA_real_)
  expect_false(isTRUE(b_up$complete))
  expect_true(is.finite(b_up$outer))

  b_lo <- uc_ate_bracket(p2, "lower", max_nodes = 0L)
  expect_identical(b_lo$inner, NA_real_)
  expect_false(isTRUE(b_lo$complete))
  expect_true(is.finite(b_lo$outer))

  ab <- NULL
  expect_warning(
    ab <- uc_ate_bounds(p2, max_nodes = 500L),
    "did not converge"
  )
  expect_identical(ab$status, "member")
  expect_identical(ab$complete, FALSE)
  expect_identical(ab$bracket_complete, c(lower = TRUE, upper = FALSE))
  expect_true(is.finite(ab$outer[2]) && ab$outer[2] >= 0.5 - 1e-6)

  p_fail <- uc_dist(0, 0, 0.80, 0.10, 0.05, 0.05, 0, 0)
  expect_no_warning(ab_nm <- uc_ate_bounds(p_fail))
  expect_identical(ab_nm$status, "non_member")
  expect_identical(ab_nm$complete, NA)
  expect_identical(ab_nm$bracket_complete, c(lower = NA, upper = NA))
})
