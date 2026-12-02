source("witness.R")
z <- readRDS("outputs/dirichlet.rds")
Q <- z$Q; wq <- z$wq; eq <- z$eq
fm <- apply(Q, 1, F_max)
cat("F_max <= 1 (all 64 images) vs Evans 4.2 on 20000 Dirichlet(0.3):\n")
print(table(F_ok = fm <= 1 + 1e-12, Evans_ok = eq))
wonly <- which(wq < 0 & eq)
k <- sapply(wonly, function(i) uc_k159_poly_check(Q[i, ])$ok)
cat("W-only detections:", length(wonly), "; of these also rejected by k159:", sum(!k), "\n")
cat("their F_max range:", range(round(fm[wonly], 4)), "\n")
# certify a few W-only detections with the exact oracle
set.seed(1)
for (i in head(wonly[k], 4)) {
  m <- uc_membership_check(Q[i, ], max_nodes = 50000L)
  cat(sprintf("draw %d: W_min = %.3g, ucbinary: %s (%s)\n", i, wq[i], m$status, m$stage))
}
