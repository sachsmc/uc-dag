if (nzchar(Sys.getenv("UC_MODULE"))) source(Sys.getenv("UC_MODULE")) else pkgload::load_all("../../r-pkg", quiet = TRUE)
S <- read.csv("reference/slice43.csv"); W <- read.csv("reference/slice43_w.csv")
for (nm in c("k1_9_c1", "k5_5_c1", "k9_2_c1")) {
  p <- as.numeric(S[S$name == nm, 2:9]); w <- as.numeric(W[W$name == nm, 2:9])
  al <- w[1:4]; be <- w[5:8]
  a0 <- al[1] + al[3]; a1 <- al[1] + al[2]; b0 <- be[1] + be[3]; b1 <- be[1] + be[2]
  ev <- uc_evans_bounds(p)
  u1 <- (b0 - ev$x0$b_lo) / (ev$x0$b_hi - ev$x0$b_lo); u2 <- (b1 - ev$x1$b_lo) / (ev$x1$b_hi - ev$x1$b_lo)
  a0lo <- max(if (b0 > 1e-12) ev$x0$p00 / b0 else 0, if (1 - b0 > 1e-12) ev$x0$p10 / (1 - b0) else 0)
  a0hi <- min(if (b0 > 1e-12) 1 - ev$x0$p01 / b0 else 1, if (1 - b0 > 1e-12) 1 - ev$x0$p11 / (1 - b0) else 1)
  a1lo <- max(if (b1 > 1e-12) ev$x1$p00 / b1 else 0, if (1 - b1 > 1e-12) ev$x1$p10 / (1 - b1) else 0)
  a1hi <- min(if (b1 > 1e-12) 1 - ev$x1$p01 / b1 else 1, if (1 - b1 > 1e-12) 1 - ev$x1$p11 / (1 - b1) else 1)
  u3 <- (a0 - a0lo) / (a0hi - a0lo); u4 <- (a1 - a1lo) / (a1hi - a1lo)
  r <- uc_exact_st_check(p, a0, a1, b0, b1, tol = 1e-12)
  cat(sprintf("%s: p=(%s)\n  witness (a0,a1,b0,b1)=(%.4f,%.4f,%.4f,%.4f) -> search coords u=(%.4f,%.4f,%.4f,%.4f)\n  exact (s,t) check at witness: ok=%s margin=%.2e | R full(25 restarts)=%s\n",
      nm, paste(signif(p, 3), collapse = ","), a0, a1, b0, b1, u1, u2, u3, u4, r$ok, r$margin,
      uc_membership_check(p)$in_uc))
}
