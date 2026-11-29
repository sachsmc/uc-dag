if (nzchar(Sys.getenv("UC_MODULE"))) source(Sys.getenv("UC_MODULE")) else pkgload::load_all("../../r-pkg", quiet = TRUE)
cuts <- uc_build_cuts()
p_ok <- uc_dist(0.02, 0, 0.04, 0.025, 0.04, 0.60, 0.275, 0)
p_k159 <- uc_dist(1/50, 0, 0, 1/40, 0, 3/5, 71/200, 0)
ev <- uc_evans_bounds(p_ok)
cat("p_ok Evans b0 range:", ev$x0$b_lo, ev$x0$b_hi, " b1 range:", ev$x1$b_lo, ev$x1$b_hi, "\n")
r <- uc_exact_st_check(p_ok, 0.15, 0.20, 0.15, 0.80)
cat("Fig 4.2 p_ok slice (0.15,0.20,0.15,0.80): ok =", r$ok, " margin =", r$margin, "\n")
# Evans single-cell at that slice?
chk_single <- function(p, a0, a1, b0, b1) {
  c(p[uc_idx(0,0,0)] <= a0*b0, p[uc_idx(0,0,1)] <= (1-a0)*b0, p[uc_idx(0,1,0)] <= a0*(1-b0), p[uc_idx(0,1,1)] <= (1-a0)*(1-b0),
    p[uc_idx(1,0,0)] <= a1*b1, p[uc_idx(1,0,1)] <= (1-a1)*b1, p[uc_idx(1,1,0)] <= a1*(1-b1), p[uc_idx(1,1,1)] <= (1-a1)*(1-b1))
}
cat("  single-cell constraints satisfied at that slice:", chk_single(p_ok, 0.15, 0.20, 0.15, 0.80), "\n")
rm <- uc_membership_check(p_ok)
cat("p_ok membership:", rm$in_uc, " witness (a0,a1,b0,b1) =",
    round(c(rm$alpha[1] + rm$alpha[3], rm$alpha[1] + rm$alpha[2], rm$beta[1] + rm$beta[3], rm$beta[1] + rm$beta[2]), 4), "\n")
# pK159: Lean witness alphaOf(1/5,1/5,1/5), betaOf(1/5,4/5,0) against ALL Orbit-1 and Orbit-24 cuts
al <- c(1/5, 0, 0, 4/5); be <- c(0, 4/5, 1/5, 0)
lhs <- as.numeric(cuts$M %*% as.numeric(outer(al, be))); rhs <- as.numeric(cuts$P %*% p_k159)
o <- cuts$orbit
cat("pK159 Lean witness: max violation on Orbit 1:", max(lhs[o == 1] - rhs[o == 1]),
    " Orbit 24:", max(lhs[o == 24] - rhs[o == 24]), " Orbit 7:", max(lhs[o == 7] - rhs[o == 7]), "\n")
# Fig 6.2 cases
td <- uc_sample_true(15L, alpha_shape = 0.3, seed = 7L)
for (i in c(3, 6, 11, 12)) {
  b <- uc_ate_bounds(td[[i]]$p, grid_n = 17L, refine = TRUE, n_restarts = 20L)
  cat(sprintf("draw %2d: Evans [%.4f, %.4f]  R-UC [%.4f, %.4f] disconnected=%s  true=%.4f\n", i,
              b$evans_bounds[1], b$evans_bounds[2], b$uc_bounds[1], b$uc_bounds[2], b$disconnected, td[[i]]$ate))
}
b <- uc_ate_bounds(p_ok, grid_n = 17L, refine = TRUE, n_restarts = 35L)
cat(sprintf("p_ok   : Evans [%.4f, %.4f]  R-UC [%.4f, %.4f] disconnected=%s\n",
            b$evans_bounds[1], b$evans_bounds[2], b$uc_bounds[1], b$uc_bounds[2], b$disconnected))
