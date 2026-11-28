# Automated tests for R/uc_binary_exact.R
mod_path <- if (file.exists("R/uc_binary_exact.R")) "R/uc_binary_exact.R" else "/home/micsac/Methods/uc-dag-hermes/R/uc_binary_exact.R"
source(mod_path)

assert_true <- function(cond, msg) {
  if (!isTRUE(cond)) stop("Assertion failed: ", msg)
}

# 1. Cut enumeration & orbit structure
cuts <- uc_build_cuts()
assert_true(nrow(cuts$P) == 204L, "Expected 204 canonical mixed cut facets")
assert_true(length(unique(cuts$orbit)) == 24L, "Expected 24 Z2^3 x Z2 symmetry orbits")
assert_true(length(cuts$rows_decoupled_104) == 104L, "Expected 104 decoupled cuts")
assert_true(length(cuts$rows_relaxation_126) == 126L, "Expected 126 relaxation cuts")

# 2. Anti-diagonal 4-cell face: anti_45_45 (TRUE), anti_40_50 (FALSE), midpoint (FALSE)
p4545 <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
r4545 <- uc_membership_check(p4545)
assert_true(r4545$in_uc, "anti_45_45 should be in UC")
assert_true(r4545$verification$lp_l_inf_error < 1e-10, "anti_45_45 LP witness should match exactly")

p4050 <- uc_dist(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
assert_true(uc_evans_bounds(p4050)$ok, "anti_40_50 must pass Evans 4.2")
assert_true(!uc_membership_check(p4050)$in_uc, "anti_40_50 must be rejected")

# Non-convexity witness (BinaryCube.lean: ucModel_not_convex)
p_c1  <- uc_dist(0, 0, 1/4, 1/4, 1/4, 1/4, 0, 0)
p_c2  <- uc_dist(0, 0, 9/16, 3/16, 1/16, 3/16, 0, 0)
p_mid <- 0.5 * p_c1 + 0.5 * p_c2
assert_true(uc_membership_check(p_c1)$in_uc, "p1 on antidiag face realizable")
assert_true(uc_membership_check(p_c2)$in_uc, "p2 on antidiag face realizable")
assert_true(!uc_membership_check(p_mid)$in_uc, "midpoint must fail UC (non-convexity)")

# 3. Lean witness pK159 (BinaryCubeAlgebraic.lean: orbit24_incomplete_for_UC)
p_k159 <- uc_dist(1/50, 0, 0, 1/40, 0, 3/5, 71/200, 0)
assert_true(uc_evans_bounds(p_k159)$ok, "pK159 must pass Evans 4.2")
assert_true(!uc_k159_poly_check(p_k159)$ok, "pK159 must fail uc_k159_poly")
assert_true(!uc_membership_check(p_k159)$in_uc, "pK159 must fail uc_membership_check")

# 4. Known hard Dirichlet(0.12) benchmark distributions (R/46-R/47)
set.seed(999)
draws <- lapply(1:1000, function(k) { p <- rgamma(8, 0.12); p / sum(p) })
for (idx in c(159, 300, 741, 976)) {
  assert_true(!uc_membership_check(draws[[idx]], mode = "full")$in_uc,
              sprintf("g%d must fail full UC", idx))
}
for (idx in c(159, 741, 976)) {
  assert_true(!uc_membership_check(draws[[idx]], mode = "relaxation_126")$in_uc,
              sprintf("g%d must fail relaxation_126", idx))
}
# Note: g300 passes the 126-cut outer relaxation by +1.2e-4 yet fails full transport LP (lp_l_inf_error > 1e-3)
r300_rel <- uc_membership_check(draws[[300]], mode = "relaxation_126")
assert_true(r300_rel$verification$lp_l_inf_error > 1e-3,
            "g300 relaxation witness must fail full transport LP")
for (idx in c(335, 483)) {
  res <- uc_membership_check(draws[[idx]], mode = "full", n_restarts = 30L)
  assert_true(res$in_uc && res$verification$lp_l_inf_error < 1e-8,
              sprintf("g%d should be UC-realizable with verified LP witness", idx))
}

# 5. Zero false rejections across 250 sparse true UC draws
true_draws <- uc_sample_true(250L, alpha_shape = 0.2, seed = 123)
fr_poly <- sum(!sapply(true_draws, function(d) uc_k159_poly_check(d$p)$ok))
fr_full <- sum(!sapply(true_draws, function(d) uc_membership_check(d$p, mode = "full", n_restarts = 15L)$in_uc))
assert_true(fr_poly == 0L, "Expected 0 false rejections from uc_k159_poly")
assert_true(fr_full == 0L, "Expected 0 false rejections from full 4D check")

# 6. Sharp ATE bounds & disconnected set verification (BinaryCubeATE.lean)
ate_4545 <- uc_ate_bounds(p4545, grid_n = 21L, refine = TRUE)
assert_true(ate_4545$in_uc, "p4545 ATE should be feasible")
assert_true(abs(ate_4545$evans_bounds[1] - (-0.8)) < 1e-9 && abs(ate_4545$evans_bounds[2] - 0) < 1e-9,
            "p4545 Evans ATE bounds should be [-0.8, 0]")
assert_true(ate_4545$disconnected, "p4545 UC ATE identification set must be disconnected")
assert_true(!uc_ate_feasible(p4545, -0.40)$feasible, "delta = -0.40 must be refuted on p4545")
assert_true(uc_ate_feasible(p4545, -0.80)$feasible && uc_ate_feasible(p4545, 0)$feasible,
            "endpoints -0.80 and 0 must be feasible on p4545")

# Interior UC draw where exact UC ATE bounds are strictly tighter than Evans 4.2
true_ate_draws <- uc_sample_true(15L, alpha_shape = 0.3, seed = 7L)
p_tight <- true_ate_draws[[3]]$p
ate_tight <- uc_ate_bounds(p_tight, grid_n = 21L, refine = TRUE, n_restarts = 15L)
assert_true(ate_tight$in_uc, "true draw #3 must have feasible ATE")
assert_true(ate_tight$uc_bounds[1] >= ate_tight$evans_bounds[1] - 1e-6 &&
            ate_tight$uc_bounds[2] <= ate_tight$evans_bounds[2] + 1e-6,
            "UC ATE bounds must be contained in Evans ATE bounds")
assert_true((ate_tight$uc_bounds[1] - ate_tight$evans_bounds[1]) > 0.05 ||
            (ate_tight$evans_bounds[2] - ate_tight$uc_bounds[2]) > 0.05,
            "true draw #3 should show strict tightening over Evans")
# Generator's true ATE must lie inside [uc_bounds[1], uc_bounds[2]]
d_true <- true_ate_draws[[3]]$ate
assert_true(d_true >= ate_tight$uc_bounds[1] - 1e-3 && d_true <= ate_tight$uc_bounds[2] + 1e-3,
            "True generator ATE must lie inside UC ATE bounds")

cat(sprintf(
  "ALL TESTS PASSED (204 cuts, 24 orbits, pK159, anti_40_50, non-convexity, g159/g300/g741/g976=FALSE, g335/g483=TRUE, ATE bounds + disconnected p4545, 0/250 false rejections)\n"
))
