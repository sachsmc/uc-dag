test_that("benchmark subset (certified)", {
  draws <- uc_benchmark_draws()
  for (idx in c(159, 976, 14)) {
    expect_uc(uc_membership_check(draws[[idx]])$status == "non_member", sprintf("g%d is not in UC", idx))
  }
  r74 <- uc_membership_check(draws[[74]], max_nodes = 500L)
  expect_uc(r74$status == "non_member" && r74$certificate == "bnb_exact" && r74$distance_lb > 0,
            "g74 (distance ~1e-9) is settled by escalation to exact arithmetic")
  expect_uc(uc_membership_check(draws[[74]], max_nodes = 500L, escalate = FALSE)$status == "unknown",
            "without escalation g74 is unknown at the default tolerances")
  for (idx in c(335, 483)) {
    res <- uc_membership_check(draws[[idx]])
    expect_uc(res$status == "member" && res$verification$lp_l_inf_error < 1e-8, sprintf("g%d is in UC", idx))
  }
})

test_that("T4 (fast part): no certified non-member among true UC draws", {
  true_draws <- lapply(uc_sample_true(30L, alpha_shape = 0.2, seed = 123), `[[`, "p")
  set.seed(2026)
  for (k in 1:15) {                                       # deterministic kernels
    al <- rgamma(4, 0.3); be <- rgamma(4, 0.3)
    true_draws[[length(true_draws) + 1L]] <- gen_uc(al / sum(al), be / sum(be), matrix(rbinom(16, 1, 0.5), 4))
  }
  for (k in 1:15) {                                       # faces: exact zeros in alpha and beta
    al <- rgamma(4, 1) * (runif(4) < 0.6); be <- rgamma(4, 1) * (runif(4) < 0.6)
    if (sum(al) == 0) al[1] <- 1; if (sum(be) == 0) be[1] <- 1
    true_draws[[length(true_draws) + 1L]] <- gen_uc(al / sum(al), be / sum(be), matrix(rbinom(16, 1, 0.5), 4))
  }
  expect_equal(length(true_draws), 60L)
  st <- vapply(true_draws, function(p) uc_membership_check(p)$status, character(1))
  expect_uc(!any(st == "non_member"), "no true UC draw may be certified non-member")
  p_k159 <- uc_pk159()
  expect_uc(!uc_k159_poly_check(p_k159)$ok && all(vapply(true_draws, function(p) uc_k159_poly_check(p)$ok, logical(1))),
            "uc_k159_poly never rejects a true UC draw")
})
