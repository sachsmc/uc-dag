if (nzchar(Sys.getenv("UC_MODULE"))) source(Sys.getenv("UC_MODULE")) else pkgload::load_all("../../r-pkg", quiet = TRUE)
set.seed(999)
draws <- lapply(1:1000, function(k) { p <- rgamma(8, 0.12); p / sum(p) })
for (k in c(14, 710, 754, 838, 848)) {
  p <- draws[[k]]
  r <- uc_membership_check(p, mode = "full")
  r2 <- uc_membership_check(p, mode = "full", n_restarts = 200L, seed = 1L)
  cat(sprintf("g%-4d R full in_uc=%s (stage %s, margin %.2e) | 200 restarts: %s | k159=%s cr=%s | min p=%.1e\n",
      k, r$in_uc, r$stage, r$margin, r2$in_uc, uc_k159_poly_check(p)$ok, uc_antidiag_cross_ratio_check(p)$ok, min(p)))
  cat("    p =", sprintf("%.3g", p), "\n")
}
