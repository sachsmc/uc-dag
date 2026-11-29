if (nzchar(Sys.getenv("UC_MODULE"))) source(Sys.getenv("UC_MODULE")) else pkgload::load_all("../../r-pkg", quiet = TRUE)
S <- read.csv("reference/slice43.csv")
dis <- c("k1_9","k1_10","k1_11","k1_12","k1_13","k1_14","k1_15","k2_7","k2_8","k2_9","k2_10","k2_12","k3_5","k3_6","k3_7","k4_4","k4_5","k4_6","k4_8","k5_3","k5_4","k5_5","k6_3","k7_2","k7_3","k7_4","k8_2","k9_1","k9_2","k10_1","k10_2","k11_1","k11_2","k12_1","k12_2","k12_4","k13_1","k13_2","k14_1","k14_2","k15_1","k15_2","k15_3")
acc <- 0; errs <- c()
for (nm in paste0(dis, "_c1")) {
  p <- as.numeric(S[S$name == nm, 2:9])
  r <- uc_membership_check(p, mode = "full", n_restarts = 150L)
  if (r$in_uc) { acc <- acc + 1; errs <- c(errs, r$verification$lp_l_inf_error) }
}
cat("R full mode, 150 restarts, accepts", acc, "/", length(dis), " (max witness LP err", signif(max(errs), 3), ")\n")
