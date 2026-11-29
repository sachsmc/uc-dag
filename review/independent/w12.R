if (nzchar(Sys.getenv("UC_MODULE"))) source(Sys.getenv("UC_MODULE")) else pkgload::load_all("../../r-pkg", quiet = TRUE)
td <- uc_sample_true(15L, alpha_shape = 0.3, seed = 7L); p <- td[[12]]$p
w <- scan("reference/w12.txt", quiet = TRUE)
# Python TYPES = (r0,r1): (0,0),(1,0),(0,1),(1,1) -- same order as R .uc_rf_pairs()
al <- w[1:4]; be <- w[5:8]
v <- uc_verify_witness(p, al, be)
cat(sprintf("witness ATE = %.4f | max cut violation = %.2e | transport LP L_inf error = %.2e\n",
            uc_ate_from_beta(be), v$cut_violation, v$lp_l_inf_error))
for (d in c(0.632, 0.633, 0.634)) {
  f1 <- uc_ate_feasible(p, d, n_restarts = 20L)$feasible
  f2 <- uc_ate_feasible(p, d, n_restarts = 200L)$feasible
  cat(sprintf("uc_ate_feasible(delta=%.3f): 20 restarts %s | 200 restarts %s\n", d, f1, f2))
}
