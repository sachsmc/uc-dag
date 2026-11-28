if (nzchar(Sys.getenv("UC_MODULE"))) source(Sys.getenv("UC_MODULE")) else pkgload::load_all("../../r-pkg", quiet = TRUE)
n_k <- 15; us <- seq(0, 0.05, length.out = n_k); vs <- us; out <- NULL
for (i in seq_len(n_k)) for (j in seq_len(n_k)) {
  p <- uc_dist(0.02, 0, us[i], 0.025, vs[j], 0.60, 0.355 - us[i] - vs[j], 0)
  cls <- if (!uc_k159_poly_check(p)$ok) 0L else if (uc_membership_check(p, mode = "full", n_restarts = 22L)$in_uc) 2L else 1L
  out <- rbind(out, c(i, j, cls, p))
}
write.csv(data.frame(name = paste0("k", out[,1], "_", out[,2], "_c", out[,3]), out[, 4:11]), "reference/slice43.csv", row.names = FALSE)
print(table(out[, 3]))
