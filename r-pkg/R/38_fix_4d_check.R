# Quick verification of why corners hit >= -1e-9 in R/37 (margin = s_hi - s_lo = -1e-10 vs actual cut_viol!)
source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/30_step1_pure_algebraic_st.R")
p4050 <- c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
p4545 <- c(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)

uc_4d_verified <- function(p, n_restarts = 20L) {
  ev_xi <- function(xi) {
    p00 <- p[idx_xyz(xi,0L,0L)]; p01 <- p[idx_xyz(xi,0L,1L)]; p10 <- p[idx_xyz(xi,1L,0L)]; p11 <- p[idx_xyz(xi,1L,1L)]
    lo <- p00+p01; hi <- 1-p10-p11; if (lo > hi) return(NULL)
    d1 <- (1+p00-p11)^2-4*p00; if (d1 < 0) return(NULL)
    lo <- max(lo, ((1+p00-p11)-sqrt(d1))/2); hi <- min(hi, ((1+p00-p11)+sqrt(d1))/2)
    d2 <- (1+p01-p10)^2-4*p01; if (d2 < 0) return(NULL)
    lo <- max(lo, ((1+p01-p10)-sqrt(d2))/2); hi <- min(hi, ((1+p01-p10)+sqrt(d2))/2)
    if (lo > hi) return(NULL)
    list(b_lo = lo, b_hi = hi, p00 = p00, p01 = p01, p10 = p10, p11 = p11)
  }
  e0 <- ev_xi(0L); e1 <- ev_xi(1L); if (is.null(e0) || is.null(e1)) return(FALSE)
  eval_u <- function(u) {
    u <- pmin(1, pmax(0, u))
    b0 <- e0$b_lo + u[1] * (e0$b_hi - e0$b_lo)
    b1 <- e1$b_lo + u[2] * (e1$b_hi - e1$b_lo)
    a0_lo <- max(if (b0 > 1e-12) e0$p00/b0 else 0, if (1-b0 > 1e-12) e0$p10/(1-b0) else 0)
    a0_hi <- min(if (b0 > 1e-12) 1-e0$p01/b0 else 1, if (1-b0 > 1e-12) 1-e0$p11/(1-b0) else 1)
    a1_lo <- max(if (b1 > 1e-12) e1$p00/b1 else 0, if (1-b1 > 1e-12) e1$p10/(1-b1) else 0)
    a1_hi <- min(if (b1 > 1e-12) 1-e1$p01/b1 else 1, if (1-b1 > 1e-12) 1-e1$p11/(1-b1) else 1)
    if (a0_lo > a0_hi + 1e-12 || a1_lo > a1_hi + 1e-12) return(-1)
    a0 <- a0_lo + u[3] * max(0, a0_hi - a0_lo)
    a1 <- a1_lo + u[4] * max(0, a1_hi - a1_lo)
    r <- exact_st_algebraic(p, a0, a1, b0, b1, tol = 1e-12)
    if (!r$ok) return(min(-1e-6, r$margin))
    # Verify actual cut violation at recovered (s, t)
    s <- r$s
    alpha <- c(s, a1 - s, a0 - s, 1 - a0 - a1 + s)
    if (any(alpha < -1e-10)) return(-1)
    alpha <- pmax(0, alpha); alpha <- alpha / sum(alpha)
    B_alpha <- matrix(0, nrow = 16, ncol = 4)
    for (i in 1:4) for (j in 1:4) B_alpha[i + 4L * (j - 1L), j] <- alpha[i]
    slope_t <- as.numeric(canon_M %*% (B_alpha %*% v_st))
    beta0 <- c(0, b1, b0, 1 - b0 - b1)
    slack <- as.numeric(canon_P %*% p) - as.numeric(canon_M %*% (B_alpha %*% beta0))
    t_lo <- max(0, b0 + b1 - 1); t_hi <- min(b0, b1)
    if (any(abs(slope_t) < 1e-13 & slack < -1e-10)) return(min(slack[abs(slope_t) < 1e-13]))
    if (any(slope_t > 1e-13)) t_hi <- min(t_hi, slack[slope_t > 1e-13] / slope_t[slope_t > 1e-13])
    if (any(slope_t < -1e-13)) t_lo <- max(t_lo, slack[slope_t < -1e-13] / slope_t[slope_t < -1e-13])
    if (t_lo > t_hi + 1e-10) return(t_hi - t_lo)
    t_mid <- 0.5 * (max(0, min(t_lo, t_hi)) + min(1, max(t_lo, t_hi)))
    beta <- pmax(0, c(t_mid, b1 - t_mid, b0 - t_mid, 1 - b0 - b1 + t_mid))
    beta <- beta / sum(beta)
    -max(as.numeric(canon_M %*% as.numeric(outer(alpha, beta))) - as.numeric(canon_P %*% p))
  }
  corners <- as.matrix(expand.grid(c(0,1), c(0,1), c(0,1), c(0,1)))
  for (i in 1:nrow(corners)) if (eval_u(corners[i, ]) >= -1e-9) return(TRUE)
  if (eval_u(c(0.5, 0.5, 0.5, 0.5)) >= -1e-9) return(TRUE)
  for (r in 1:n_restarts) {
    u0 <- runif(4)
    fit <- optim(u0, function(u) -eval_u(u) + 10 * sum(pmax(0, -u) + pmax(0, u - 1)),
                 method = "Nelder-Mead", control = list(maxit = 200))
    if (eval_u(fit$par) >= -1e-9) return(TRUE)
  }
  FALSE
}

p_diag <- c(0.113468, 0.030549, 3e-06, 0, 6.3e-05, 6e-06, 0.221597, 0.634314); p_diag <- p_diag / sum(p_diag)
set.seed(999); draws <- lapply(1:300, function(k) { p <- rgamma(8, 0.12); p / sum(p) })
cat("anti_45_45 (should be TRUE) :", uc_4d_verified(p4545), "\n")
cat("anti_40_50 (should be FALSE):", uc_4d_verified(p4050), "\n")
cat("p_diag     (should be FALSE):", uc_4d_verified(p_diag), "\n")
cat("g159       (should be FALSE):", uc_4d_verified(draws[[159]]), "\n")
