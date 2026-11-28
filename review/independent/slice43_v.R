if (nzchar(Sys.getenv("UC_MODULE"))) source(Sys.getenv("UC_MODULE")) else pkgload::load_all("../../r-pkg", quiet = TRUE)
options(digits = 17)
S <- read.csv("reference/slice43.csv"); W <- read.csv("reference/slice43_w.csv", colClasses = c("character", rep("numeric", 8)))
out <- t(sapply(seq_len(nrow(W)), function(k) {
  p <- as.numeric(S[S$name == W$name[k], 2:9])
  v <- uc_verify_witness(p, as.numeric(W[k, 2:5]), as.numeric(W[k, 6:9]))
  c(cut = v$cut_violation, lp = v$lp_l_inf_error, minp = min(p))
}))
cat("oracle witnesses (", nrow(W), "): max 204-cut violation =", signif(max(out[, 1]), 3),
    " max transport LP L_inf error =", signif(max(out[, 2]), 3), "\n")
cat("points with witness LP err < 1e-9:", sum(out[, 2] < 1e-9), "\n")
print(head(cbind(W$name, signif(out, 3)), 8))
