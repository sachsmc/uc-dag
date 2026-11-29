if (nzchar(Sys.getenv("UC_MODULE"))) source(Sys.getenv("UC_MODULE")) else pkgload::load_all("../../r-pkg", quiet = TRUE)
B <- read.csv("reference/boundary_members.csv"); W <- read.csv("reference/boundary_w.csv")
o <- t(sapply(seq_len(nrow(W)), function(k) {
  p <- as.numeric(B[B$name == W$name[k], 4:11])
  v <- uc_verify_witness(p, as.numeric(W[k, 2:5]), as.numeric(W[k, 6:9]))
  c(v$cut_violation, v$lp_l_inf_error)
}))
rownames(o) <- W$name
cat("max 204-cut violation:", signif(max(o[, 1]), 3), " max LP L_inf err:", signif(max(o[, 2]), 3), "\n")
cat("witnesses with LP err < 1e-9:", sum(o[, 2] < 1e-9), "/", nrow(o), "\n")
print(signif(o[o[, 2] >= 1e-9, , drop = FALSE], 3))
