if (nzchar(Sys.getenv("UC_MODULE"))) source(Sys.getenv("UC_MODULE")) else pkgload::load_all("../../r-pkg", quiet = TRUE)
cat("=== Fig 4.1 Panel A slice ===\n")
# vignette text: p110 = (1 - eps - 0.05) - x - y; code/plot title use 0.90 - x - y with eps = 0
x <- 0.45; y <- 0.45
cat("sum of cells under plotted slice (p110 = 0.90-x-y):", 0 + 0 + x + (0.90 - x - y) + 0.05 + y, "\n")
cat("anti_45_45 on plotted curve 0.05x = (0.90-x-y)y ?", 0.05 * x, "vs", (0.90 - x - y) * y, "\n")
cat("anti_45_45 on corrected curve 0.05x = (0.95-x-y)y ?", 0.05 * x, "vs", (0.95 - x - y) * y, "\n")
# Is Evans 4.2 satisfied on the whole (corrected) triangle?
fails <- 0; tot <- 0
for (xx in seq(0, 0.95, by = 0.01)) for (yy in seq(0, 0.95 - xx, by = 0.01)) {
  tot <- tot + 1
  p <- c(0, 0, xx, 0.95 - xx - yy, 0.05, yy, 0, 0)
  if (!uc_evans_bounds(p)$ok) fails <- fails + 1
}
cat("grid points in corrected eps=0 triangle failing Evans 4.2:", fails, "/", tot, "\n")
cat("e.g. (x,y)=(0.80,0.05) Evans ok?", uc_evans_bounds(c(0,0,0.80,0.10,0.05,0.05,0,0))$ok,
    "  (analytic: need sqrt(p001)+sqrt(p010) <= 1 ->", sqrt(0.05) + sqrt(0.80), ")\n")

cat("\n=== uc_evans_bounds vs brute-force grid over (a,b) ===\n")
set.seed(11); mism <- 0
for (r in 1:300) {
  p <- rgamma(8, 0.5); p <- p / sum(p)
  ok_cf <- uc_evans_bounds(p)$ok
  g <- seq(0, 1, length.out = 401)
  okx <- sapply(0:1, function(xi) {
    q <- p[c(uc_idx(xi,0,0), uc_idx(xi,0,1), uc_idx(xi,1,0), uc_idx(xi,1,1))]
    A <- outer(g, g, function(a, b) q[1] <= a*b + 1e-9 & q[2] <= (1-a)*b + 1e-9 & q[3] <= a*(1-b) + 1e-9 & q[4] <= (1-a)*(1-b) + 1e-9)
    any(A)
  })
  if (ok_cf != all(okx)) mism <- mism + 1
}
cat("mismatches (closed form vs 401x401 grid):", mism, "/ 300\n")

cat("\n=== Harder true-UC draws: deterministic q in {0,1} ===\n")
rf <- .uc_rf_pairs()
gen <- function(shape, det = TRUE) {
  al <- rgamma(4, shape); al <- al / sum(al); be <- rgamma(4, shape); be <- be / sum(be)
  qx <- matrix(if (det) rbinom(16, 1, 0.5) else runif(16), 4, 4)
  p <- numeric(8)
  for (rz in 1:4) for (ry in 1:4) {
    m <- al[rz] * be[ry]
    p[uc_idx(0, rf$b0[ry], rf$b0[rz])] <- p[uc_idx(0, rf$b0[ry], rf$b0[rz])] + qx[rz, ry] * m
    p[uc_idx(1, rf$b1[ry], rf$b1[rz])] <- p[uc_idx(1, rf$b1[ry], rf$b1[rz])] + (1 - qx[rz, ry]) * m
  }
  list(p = p, al = al, be = be)
}
set.seed(2026)
res <- list()
for (shape in c(1, 0.3)) {
  fr <- 0; frk <- 0; frc <- 0; N <- 150; bad <- list()
  for (k in 1:N) {
    d <- gen(shape)
    if (!uc_k159_poly_check(d$p)$ok) frk <- frk + 1
    if (!uc_antidiag_cross_ratio_check(d$p)$ok) frc <- frc + 1
    r <- uc_membership_check(d$p, mode = "full")
    if (!r$in_uc) { fr <- fr + 1; bad[[length(bad) + 1]] <- d }
  }
  cat(sprintf("shape=%.1f deterministic q: full-mode false rejections %d/%d | k159 %d | cross-ratio %d\n", shape, fr, N, frk, frc))
  res[[as.character(shape)]] <- bad
}
saveRDS(res, "reference/false_rej.rds")
