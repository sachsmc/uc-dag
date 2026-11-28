# Automated tests for R/uc_binary_exact.R (fast suite; the slow regression suite is
# tests/test_uc_certified_slow.R). Reference values: ../review/independent/reference/.
mod_path <- if (file.exists("R/uc_binary_exact.R")) "R/uc_binary_exact.R" else "/home/micsac/Methods/uc-dag-hermes/r-pkg/R/uc_binary_exact.R"
source(mod_path)

assert_true <- function(cond, msg) {
  if (!isTRUE(cond)) stop("Assertion failed: ", msg)
}
t_start <- proc.time()[["elapsed"]]

# 1. Cut enumeration & orbit structure
cuts <- uc_build_cuts()
assert_true(nrow(cuts$P) == 204L, "Expected 204 canonical mixed cut facets")
assert_true(length(unique(cuts$orbit)) == 24L, "Expected 24 Z2^3 x Z2 symmetry orbits")
assert_true(length(cuts$rows_decoupled_104) == 104L, "Expected 104 decoupled cuts")
assert_true(length(cuts$rows_relaxation_126) == 126L, "Expected 126 relaxation cuts")
assert_true(sum(cuts$orbit == 1L) == 8L, "Orbit 1 (Evans 4.2) has 8 cuts")
assert_true(all(cuts$D0[cuts$orbit == 24L] == 4), "Orbit 24 cuts have D0 = +4")

# T7. The explicit (U0, U1) pairs of Lean's orbit24_incomplete_for_UC are exactly R's
# Orbit-1 and Orbit-24 rows.
yz <- expand.grid(y = 0:1, z = 0:1)
pair_key <- function(U0, U1) {
  f <- function(U) paste(sort(apply(U, 1, paste, collapse = "")), collapse = ",")
  paste(f(U0), f(U1), sep = "|")
}
row_key <- function(k) {
  P <- cuts$P[k, ]
  U0 <- yz[P[uc_idx(0L, yz$y, yz$z)] == 1, , drop = FALSE]
  U1 <- yz[P[uc_idx(1L, yz$y, yz$z)] == 1, , drop = FALSE]
  pair_key(U0, U1)
}
lean_pairs <- c(
  lapply(seq_len(4), function(k) list(yz[-k, ], yz)),             # xi = 0: (univ.erase (y, z), univ)
  lapply(seq_len(4), function(k) list(yz, yz[-k, ])),             # xi = 1: (univ, univ.erase (y, z))
  list(list(yz[yz$y == yz$z, ], yz[yz$y == yz$z, ]),              # diagonal Orbit-24 cut
       list(yz[yz$y != yz$z, ], yz[yz$y != yz$z, ])))             # anti-diagonal Orbit-24 cut
lean_keys <- vapply(lean_pairs, function(u) pair_key(u[[1]], u[[2]]), character(1))
r_keys <- vapply(which(cuts$orbit %in% c(1L, 24L)), row_key, character(1))
assert_true(setequal(lean_keys, r_keys) && length(r_keys) == 10L,
            "Lean Orbit-1/24 pairs must equal R's Orbit-1 and Orbit-24 rows")

# T1. Lean-proved examples
p4545 <- uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
r4545 <- uc_membership_check(p4545)
assert_true(r4545$status == "member" && isTRUE(r4545$in_uc), "anti_45_45 is in UC")
assert_true(r4545$verification$lp_l_inf_error < 1e-10, "anti_45_45 witness verifies")
p4050 <- uc_dist(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
assert_true(uc_evans_bounds(p4050)$ok, "anti_40_50 passes Evans 4.2")
assert_true(uc_membership_check(p4050)$status == "non_member", "anti_40_50 is not in UC")
p_c1  <- uc_dist(0, 0, 1/4, 1/4, 1/4, 1/4, 0, 0)
p_c2  <- uc_dist(0, 0, 9/16, 3/16, 1/16, 3/16, 0, 0)
p_mid <- 0.5 * p_c1 + 0.5 * p_c2
assert_true(uc_membership_check(p_c1)$status == "member", "p1 on the anti-diagonal face is in UC")
assert_true(uc_membership_check(p_c2)$status == "member", "p2 on the anti-diagonal face is in UC")
assert_true(uc_membership_check(p_mid)$status == "non_member", "midpoint is not in UC (non-convexity)")
assert_true(uc_certify(p_mid, certificates = FALSE)$status == "non_member", "midpoint refuted by branch-and-bound alone")
p_k159 <- uc_dist(1/50, 0, 0, 1/40, 0, 3/5, 71/200, 0)
assert_true(uc_evans_bounds(p_k159)$ok, "pK159 passes Evans 4.2")
assert_true(!uc_k159_poly_check(p_k159)$ok, "pK159 fails uc_k159_poly")
assert_true(uc_membership_check(p_k159)$status == "non_member", "pK159 is not in UC")
p_ok <- uc_dist(0.02, 0, 0.04, 0.025, 0.04, 0.60, 0.275, 0)
assert_true(uc_membership_check(p_ok)$status == "member", "p_ok is in UC")
# exact rational certificates for the rational Lean witnesses
q <- gmp::as.bigq
rK <- uc_certify(q(c("1/50", "0", "0", "1/40", "0", "3/5", "71/200", "0")), exact = TRUE)
r40 <- uc_certify(q(c("0", "0", "2/5", "1/20", "1/20", "1/2", "0", "0")), exact = TRUE)
assert_true(rK$status == "non_member" && rK$certificate == "bnb_exact" && rK$distance_lb > 0,
            "pK159 certified non-member in exact arithmetic")
assert_true(r40$status == "non_member" && r40$certificate == "bnb_exact" && r40$distance_lb > 0,
            "anti_40_50 certified non-member in exact arithmetic")
rK_mc <- uc_membership_check(q(c("1/50", "0", "0", "1/40", "0", "3/5", "71/200", "0")), exact = TRUE)
assert_true(rK_mc$status == "non_member" && rK_mc$certificate == "bnb_exact" && rK_mc$distance_lb > 0,
            "uc_membership_check preserves bigq input in exact mode")

# Regression (B2): Evans-failing distributions must not crash under exact = TRUE or Orbit-1-free custom cuts
p_fail_evans <- uc_dist(0, 0, 0.80, 0.10, 0.05, 0.05, 0, 0)
assert_true(!uc_evans_bounds(p_fail_evans)$ok, "p_fail_evans fails Evans 4.2")
r_fe_ex <- uc_membership_check(p_fail_evans, exact = TRUE)
assert_true(r_fe_ex$status == "non_member" && r_fe_ex$certificate == "bnb_exact" && r_fe_ex$distance_lb > 0,
            "uc_membership_check(exact = TRUE) handles Evans-failing p without crashing")
r_fe_o24 <- uc_membership_check(p_fail_evans, mode = "custom", cut_rows = cuts$rows_orbit24)
assert_true(r_fe_o24$status %in% c("passes", "fails"),
            "uc_membership_check(custom, no Orbit 1) handles Evans-failing p without crashing")
r_fe_ate <- uc_ate_feasible(p_fail_evans, 0, exact = TRUE)
assert_true(r_fe_ate$status == "infeasible" && r_fe_ate$certificate == "bnb_exact",
            "uc_ate_feasible(exact = TRUE) handles Evans-failing p without crashing")

# T9. Status semantics
set.seed(999)
draws <- lapply(1:1000, function(k) { p <- rgamma(8, 0.12); p / sum(p) })
g300 <- draws[[300]]
r300_rel <- uc_membership_check(g300, mode = "relaxation_126")
assert_true(r300_rel$status == "passes" && is.null(r300_rel$in_uc),
            "relaxation modes report passes/fails and no in_uc")
assert_true(r300_rel$verification$lp_l_inf_error > 1e-3,
            "g300's relaxation witness is not a UC realization")
assert_true(uc_membership_check(g300, mode = "evans_only")$status == "passes", "evans_only is a relaxation")
r300 <- uc_membership_check(g300)
assert_true(r300$status == "non_member" && r300$certificate == "bnb" && r300$distance_lb > 0,
            "g300 certified non-member with a distance lower bound")
assert_true(is.finite(r300$margin) && r300$margin != -1e-6, "heuristic merit is not floored at -1e-6")
assert_true(uc_membership_check(g300, certify = FALSE)$status == "unknown",
            "a failed heuristic search alone gives 'unknown', not 'non_member'")

# T8. Certificate gating
rows_o1_24 <- which(cuts$orbit %in% c(1L, 24L))
assert_true(!uc_certificate_allowed("k159", "relaxation", rows_o1_24), "k159 needs Orbits 1 and 7")
assert_true(uc_certificate_allowed("k159", "relaxation", cuts$rows_decoupled_104), "k159 allowed with the 104 cuts")
assert_true(!uc_certificate_allowed("cross_ratio", "relaxation", cuts$rows_relaxation_126),
            "cross-ratio is valid in full mode only")
assert_true(uc_membership_check(p_k159, mode = "custom", cut_rows = rows_o1_24)$status == "passes",
            "pK159 passes the {Orbit 1, Orbit 24} relaxation (k159 must not be applied)")
# Regression (B3): uc_ate_feasible must not apply Evans ATE bounds when Orbit 1 is absent
assert_true(uc_ate_feasible(p4545, 0.5, mode = "custom", cut_rows = cuts$rows_orbit24)$status == "feasible",
            "uc_ate_feasible gates Evans ATE bounds on Orbit 1 presence")

# T6 (fast part). Monotone relaxation verdicts along nested cut families
fam <- list(cuts$rows_decoupled_104, which(cuts$orbit %in% c(cuts$decoupled_orbits, 24L)),
            cuts$rows_relaxation_126, seq_len(204))
for (idx in c(300, 976)) {
  caught <- vapply(fam, function(rows) {
    uc_membership_check(draws[[idx]], mode = "custom", cut_rows = rows, pure = TRUE)$status == "fails"
  }, logical(1))
  assert_true(all(diff(caught) >= 0), sprintf("g%d: verdicts must be monotone in the cut family", idx))
}
# Regression: lp_solve's default scaling once let a 126-cut witness with violation 4.5e-7
# through; witnesses are now checked a posteriori.
r754 <- uc_membership_check(draws[[754]], mode = "relaxation_126", pure = TRUE)
assert_true(r754$status == "fails", "g754 fails the 126-cut relaxation (as it fails the 106-cut subset)")

# Benchmark subset (certified)
for (idx in c(159, 976, 14)) {
  assert_true(uc_membership_check(draws[[idx]])$status == "non_member", sprintf("g%d is not in UC", idx))
}
r74 <- uc_membership_check(draws[[74]], max_nodes = 500L)
assert_true(r74$status == "non_member" && r74$certificate == "bnb_exact" && r74$distance_lb > 0,
            "g74 (distance ~1e-9) is settled by escalation to exact arithmetic")
assert_true(uc_membership_check(draws[[74]], max_nodes = 500L, escalate = FALSE)$status == "unknown",
            "without escalation g74 is unknown at the default tolerances")
for (idx in c(335, 483)) {
  res <- uc_membership_check(draws[[idx]])
  assert_true(res$status == "member" && res$verification$lp_l_inf_error < 1e-8, sprintf("g%d is in UC", idx))
}

# T4 (fast part). No certified non-member among true UC draws
rf <- .uc_rf_pairs()
gen_uc <- function(al, be, qx) {
  p <- numeric(8)
  for (rz in 1:4) for (ry in 1:4) {
    m <- al[rz] * be[ry]
    p[uc_idx(0, rf$b0[ry], rf$b0[rz])] <- p[uc_idx(0, rf$b0[ry], rf$b0[rz])] + qx[rz, ry] * m
    p[uc_idx(1, rf$b1[ry], rf$b1[rz])] <- p[uc_idx(1, rf$b1[ry], rf$b1[rz])] + (1 - qx[rz, ry]) * m
  }
  p
}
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
st <- vapply(true_draws, function(p) uc_membership_check(p)$status, character(1))
assert_true(!any(st == "non_member"), "no true UC draw may be certified non-member")
assert_true(!uc_k159_poly_check(p_k159)$ok && all(vapply(true_draws, function(p) uc_k159_poly_check(p)$ok, logical(1))),
            "uc_k159_poly never rejects a true UC draw")

# T5. ATE
ate_4545 <- uc_ate_bounds(p4545)
assert_true(max(abs(ate_4545$evans_bounds - c(-0.8, 0))) < 1e-9, "p4545 Evans ATE bounds are [-0.8, 0]")
assert_true(max(abs(ate_4545$inner - c(-0.8, 0))) < 1e-6, "p4545 UC ATE extremes are -0.8 and 0")
assert_true(ate_4545$disconnected, "p4545 identified set is disconnected")
assert_true(any(vapply(ate_4545$certified_gaps, function(g) g[1] <= -0.79 && g[2] >= -0.01, logical(1))),
            "p4545 has a certified gap containing [-0.79, -0.01]")
assert_true(uc_ate_feasible(p4545, -0.40)$status == "infeasible", "delta = -0.40 is infeasible on p4545")
assert_true(uc_ate_feasible(p4545, -0.80)$status == "feasible" && uc_ate_feasible(p4545, 0)$status == "feasible",
            "the endpoints -0.80 and 0 are feasible on p4545")
td <- uc_sample_true(15L, alpha_shape = 0.3, seed = 7L)
b12 <- uc_ate_bracket(td[[12]]$p, "upper")
assert_true(abs(b12$inner - 0.6350) < 2e-4 && b12$outer >= b12$inner && b12$outer - b12$inner <= 2e-4,
            "draw 12 upper ATE bracket matches the reference [0.6349, 0.6351]")
b3 <- uc_ate_bracket(td[[3]]$p, "lower")
assert_true(abs(b3$inner - (-0.0801)) < 2e-4, "draw 3 lower ATE bound matches the reference")
assert_true(b3$inner > uc_evans_ate_bounds(td[[3]]$p)$ate_lo + 0.05, "draw 3 is strictly tighter than Evans")
# Regression (B1): uc_ate_bracket outer bound must remain valid even when queue empties via gap_tol pruning
for (cs in list(list(3L, "upper"), list(6L, "upper"), list(11L, "lower"))) {
  bc <- uc_ate_bracket(td[[cs[[1]]]]$p, cs[[2]], gap_tol = 1e-2)
  bf <- uc_ate_bracket(td[[cs[[1]]]]$p, cs[[2]], gap_tol = 1e-4)
  if (cs[[2]] == "upper") {
    assert_true(bc$outer >= bf$inner - 1e-9 && bc$outer <= bc$inner + 1e-2 + 1e-9,
                sprintf("draw %d upper coarse outer bound contains finer witness", cs[[1]]))
  } else {
    assert_true(bc$outer <= bf$inner + 1e-9 && bc$outer >= bc$inner - 1e-2 - 1e-9,
                sprintf("draw %d lower coarse outer bound contains finer witness", cs[[1]]))
  }
}

cat(sprintf("ALL FAST TESTS PASSED in %.0f s (204 cuts, 24 orbits, Lean examples incl. exact mode, status semantics, gating, monotonicity, benchmark subset, %d true UC draws, ATE brackets and certified gap)\n",
            proc.time()[["elapsed"]] - t_start, length(true_draws)))
