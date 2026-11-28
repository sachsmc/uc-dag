if (nzchar(Sys.getenv("UC_MODULE"))) source(Sys.getenv("UC_MODULE")) else pkgload::load_all("../../r-pkg", quiet = TRUE)
n_g <- 23; xs <- seq(0.01, 0.85, length.out = n_g); ys <- xs
out <- NULL
for (i in seq_len(n_g)) for (j in seq_len(n_g)) {
  c_val <- 0.87 - xs[i] - ys[j]; if (c_val < 0) next
  p <- uc_dist(0.04, 0, xs[i], c_val, 0.05, ys[j], 0, 0.04)
  cls <- if (!uc_evans_bounds(p)$ok) 0L else if (uc_membership_check(p, mode = "full", n_restarts = 6L)$in_uc) 2L else 1L
  out <- rbind(out, c(i, j, cls, p))
}
write.csv(data.frame(name = paste0("s", out[,1], "_", out[,2], "_c", out[,3]), out[, 4:11]), "reference/slice.csv", row.names = FALSE)
print(table(out[, 3]))
