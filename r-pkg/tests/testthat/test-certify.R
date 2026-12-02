test_that("L3: .uc_lpcdd_bound returns Inf on inconsistent boxes instead of fabricating 1", {
  p <- uc_dist(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
  p_ex <- .uc_as_exact_p(p)
  prob_full <- .uc_bnb_problem(p, mode = "full", p_exact = p_ex)
  cuts <- uc_build_cuts()
  prob_rel <- .uc_bnb_problem(p, mode = "relaxation", cut_rows = cuts$rows_evans, p_exact = p_ex)

  # Box with empty intersection with the alpha simplex (sum(aL) > 1)
  box_sum_gt1 <- list(aL = c(0.4, 0.4, 0.4, 0), aU = c(1, 1, 1, 1),
                      bL = rep(0, 4), bU = rep(1, 4))
  # Box with empty intersection with the alpha simplex (sum(aU) < 1)
  box_sum_lt1 <- list(aL = rep(0, 4), aU = c(0.2, 0.2, 0.2, 0.2),
                      bL = rep(0, 4), bU = rep(1, 4))
  # Box with inverted bounds (aL[1] > aU[1])
  box_inv <- list(aL = c(0.6, 0, 0, 0), aU = c(0.4, 1, 1, 1),
                  bL = rep(0, 4), bU = rep(1, 4))

  for (box in list(box_sum_gt1, box_sum_lt1, box_inv)) {
    lb_full <- .uc_lpcdd_bound(prob_full, box)
    expect_uc(identical(lb_full, Inf), "full-mode inconsistent box returns Inf (not 1)")
    expect_uc(min(1.5, as.numeric(lb_full)) == 1.5,
              "min(distance_lb, Inf) preserves finite bounds > 1")

    lb_rel <- .uc_lpcdd_bound(prob_rel, box)
    expect_uc(identical(lb_rel, Inf), "relaxation-mode inconsistent box returns Inf (not 1)")
  }

  # Positive-distance feasible box still returns a finite exact rational bound
  box_pos <- list(aL = rep(0.25, 4), aU = rep(0.25, 4),
                  bL = rep(0.25, 4), bU = rep(0.25, 4))
  lb_pos <- .uc_lpcdd_bound(prob_full, box_pos)
  expect_uc(inherits(lb_pos, "bigq") && isTRUE(lb_pos > 0) && is.finite(as.numeric(lb_pos)),
            "positive-residual feasible box returns a finite positive bigq")
  expect_uc(abs(as.numeric(lb_pos) - 0.925) < 1e-12,
            "positive-residual point box matches exact L1 distance")

  # Zero-residual feasible box returns exact 0
  lb_root <- .uc_lpcdd_bound(prob_full, .uc_full_box())
  expect_uc(inherits(lb_root, "bigq") && isTRUE(lb_root == 0),
            "feasible root relaxation box returns exact bigq(0)")
})

test_that("L3: .uc_prune_bound handles LP status 2 cleanly in both float and exact modes", {
  p <- uc_dist(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
  prob <- .uc_bnb_problem(p, mode = "full", p_exact = .uc_as_exact_p(p))

  box_empty <- list(aL = c(0.4, 0.4, 0.4, 0), aU = c(1, 1, 1, 1),
                    bL = rep(0, 4), bU = rep(1, 4))
  nd_empty <- .uc_node_lp(prob, box_empty, sens = TRUE)
  expect_uc(nd_empty$status == 2L, "inconsistent box produces LP status 2")

  # Float mode: prunes infeasible box with Inf without counting an LP failure
  pr_float <- .uc_prune_bound(prob, box_empty, nd_empty, exact = FALSE)
  expect_uc(identical(pr_float$bound, Inf) && !pr_float$fallback && !pr_float$lp_failure,
            "float mode prunes status-2 box with Inf and no lp_failure")

  # Exact mode: verifies status 2 via lpcdd before pruning with Inf
  pr_exact <- .uc_prune_bound(prob, box_empty, nd_empty, exact = TRUE)
  expect_uc(identical(pr_exact$bound, Inf) && pr_exact$fallback && !pr_exact$lp_failure,
            "exact mode verifies status-2 box via lpcdd and prunes with Inf")

  # Exact mode on spurious status 2 for a feasible zero-residual box: keeps and splits
  fake_status2 <- list(status = 2L, obj = 0, x = NULL, duals = NULL, G = NULL, h = NULL)
  pr_spurious_zero <- .uc_prune_bound(prob, .uc_full_box(), fake_status2, exact = TRUE)
  expect_uc(is.na(pr_spurious_zero$bound) && pr_spurious_zero$fallback && pr_spurious_zero$lp_failure,
            "exact mode refuses to prune a feasible box with spurious LP status 2")

  # Exact mode on spurious status 2 for a positive-residual box: returns finite exact bound
  box_pos <- list(aL = rep(0.25, 4), aU = rep(0.25, 4),
                  bL = rep(0.25, 4), bU = rep(0.25, 4))
  pr_spurious_pos <- .uc_prune_bound(prob, box_pos, fake_status2, exact = TRUE)
  expect_uc(is.finite(pr_spurious_pos$bound) && abs(pr_spurious_pos$bound - 0.925) < 1e-12 &&
              pr_spurious_pos$fallback && !pr_spurious_pos$lp_failure,
            "exact mode recovers finite exact bound on spurious LP status 2 for positive box")

  # Exact mode fallback from status 0 (no/bad duals) on an inconsistent box: returns Inf (not 1)
  fake_status0_empty <- list(status = 0L, obj = 0.5, x = NULL, duals = NULL, G = matrix(0, 0, prob$nv), h = numeric(0))
  pr_fallback_empty <- .uc_prune_bound(prob, box_empty, fake_status0_empty, exact = TRUE)
  expect_uc(identical(pr_fallback_empty$bound, Inf) && pr_fallback_empty$fallback && !pr_fallback_empty$lp_failure,
            "exact mode status-0 fallback on inconsistent box returns Inf (not 1)")

  # Non-2 LP failure (e.g. timeout status 7) still keeps and splits
  fake_timeout <- list(status = 7L, obj = 0, x = NULL, duals = NULL, G = NULL, h = NULL)
  pr_timeout <- .uc_prune_bound(prob, box_empty, fake_timeout, exact = TRUE)
  expect_uc(is.na(pr_timeout$bound) && !pr_timeout$fallback && pr_timeout$lp_failure,
            "non-infeasibility LP failure keeps the box and records lp_failure")
})
