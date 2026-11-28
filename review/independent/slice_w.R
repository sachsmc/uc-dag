if (nzchar(Sys.getenv("UC_MODULE"))) source(Sys.getenv("UC_MODULE")) else pkgload::load_all("../../r-pkg", quiet = TRUE)
S <- read.csv("reference/slice.csv"); W <- read.csv("reference/slice_w.csv")
errs <- c(); r6 <- c(); r100 <- c()
for (k in seq_len(nrow(W))) {
  p <- as.numeric(S[S$name == W$name[k], 2:9])
  v <- uc_verify_witness(p, as.numeric(W[k, 2:5]), as.numeric(W[k, 6:9]))
  errs <- c(errs, max(v$cut_violation, v$lp_l_inf_error))
  r100 <- c(r100, uc_membership_check(p, mode = "full", n_restarts = 100L)$in_uc)
}
cat("oracle witnesses verified by R uc_verify_witness: max(cut viol, LP L_inf err) over", nrow(W), "points =", signif(max(errs), 3), "\n")
cat("of these, R full mode with 100 restarts now accepts:", sum(r100), "/", nrow(W), "\n")
