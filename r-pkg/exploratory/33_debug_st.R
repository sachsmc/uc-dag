# Debug why uc_4d_exact_solve printed -6.74e-10 on anti_40_50!
source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/30_step1_pure_algebraic_st.R")
p4050 <- c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)

# Reproduce eval_u and print the exact winning parameter!
evans_ab_boxes <- function(p) {
  ev_xi <- function(xi) {
    p00 <- p[idx_xyz(xi,0L,0L)]; p01 <- p[idx_xyz(xi,0L,1L)]
    p10 <- p[idx_xyz(xi,1L,0L)]; p11 <- p[idx_xyz(xi,1L,1L)]
    lo <- p00 + p01; hi <- 1 - p10 - p11; if (lo > hi) return(NULL)
    d1 <- (1 + p00 - p11)^2 - 4 * p00; if (d1 < 0) return(NULL)
    lo <- max(lo, ((1 + p00 - p11) - sqrt(d1)) / 2); hi <- min(hi, ((1 + p00 - p11) + sqrt(d1)) / 2)
    d2 <- (1 + p01 - p10)^2 - 4 * p01; if (d2 < 0) return(NULL)
    lo <- max(lo, ((1 + p01 - p10) - sqrt(d2)) / 2); hi <- min(hi, ((1 + p01 - p10) + sqrt(d2)) / 2)
    if (lo > hi) return(NULL)
    list(b_lo = lo, b_hi = hi, p00 = p00, p01 = p01, p10 = p10, p11 = p11)
  }
  list(e0 = ev_xi(0L), e1 = ev_xi(1L))
}
bx <- evans_ab_boxes(p4050); e0 <- bx$e0; e1 <- bx$e1
eval_u <- function(u) {
  u <- pmin(1 - 1e-12, pmax(1e-12, u))
  b0 <- e0$b_lo + u[1] * (e0$b_hi - e0$b_lo)
  b1 <- e1$b_lo + u[2] * (e1$b_hi - e1$b_lo)
  a0_lo <- max(if (b0 > 1e-12) e0$p00 / b0 else 0, if (1 - b0 > 1e-12) e0$p10 / (1 - b0) else 0)
  a0_hi <- min(if (b0 > 1e-12) 1 - e0$p01 / b0 else 1, if (1 - b0 > 1e-12) 1 - e0$p11 / (1 - b0) else 1)
  a1_lo <- max(if (b1 > 1e-12) e1$p00 / b1 else 0, if (1 - b1 > 1e-12) e1$p10 / (1 - b1) else 0)
  a1_hi <- min(if (b1 > 1e-12) 1 - e1$p01 / b1 else 1, if (1 - b1 > 1e-12) 1 - e1$p11 / (1 - b1) else 1)
  if (a0_lo > a0_hi + 1e-12 || a1_lo > a1_hi + 1e-12) return(-1)
  a0 <- a0_lo + u[3] * max(0, a0_hi - a0_lo)
  a1 <- a1_lo + u[4] * max(0, a1_hi - a1_lo)
  exact_st_algebraic(p4050, a0, a1, b0, b1)$margin
}

fit <- optim(c(0.5, 0.5, 0.5, 0.5), function(u) -eval_u(1 / (1 + exp(-u))),
             method = "Nelder-Mead", control = list(maxit = 180))
u <- 1 / (1 + exp(-fit$par))
u <- pmin(1 - 1e-12, pmax(1e-12, u))
b0 <- e0$b_lo + u[1] * (e0$b_hi - e0$b_lo); b1 <- e1$b_lo + u[2] * (e1$b_hi - e1$b_lo)
a0_lo <- max(e0$p00 / b0, e0$p10 / (1 - b0)); a0_hi <- min(1 - e0$p01 / b0, 1 - e0$p11 / (1 - b0))
a1_lo <- max(e1$p00 / b1, e1$p10 / (1 - b1)); a1_hi <- min(1 - e1$p01 / b1, 1 - e1$p11 / (1 - b1))
a0 <- a0_lo + u[3] * max(0, a0_hi - a0_lo); a1 <- a1_lo + u[4] * max(0, a1_hi - a1_lo)
res <- exact_st_algebraic(p4050, a0, a1, b0, b1)
cat("u =", u, "\n")
cat("a0, a1, b0, b1 =", a0, a1, b0, b1, "\n")
cat("res = "); print(res)
# Check ALL 204 cuts directly at (a0, a1, res$s, b0, b1, t=b0)!!
s <- res$s
alpha <- c(s, a1 - s, a0 - s, 1 - a0 - a1 + s)
cat("alpha =", alpha, "\n")
cat("Any alpha < 0?", any(alpha < 0), "\n")
