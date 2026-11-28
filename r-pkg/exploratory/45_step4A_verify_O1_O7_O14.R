# NOTE (superseded): membership/coverage conclusions in this exploratory script rest on a
# heuristic search. Certified results: inst/scripts/certify_benchmarks.R. See exploratory/EXPLORATORY.md.
# Step 4A: Verify uc_4d_verified on the 6 non-O7 gaps + check {O1, O7, O14} (40 cuts)
# and test explicit p-only Orbit-14 bounds!
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/44_step4A_O7_O14_analytic.R")

# Exact 4D Evans-box verifier from R/38
uc_4d_verified <- function(p, n_restarts = 20L, cut_rows = seq_len(nrow(canon_P))) {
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
    r <- exact_st_algebraic(p, a0, a1, b0, b1, cut_rows = cut_rows, tol = 1e-12)
    if (!r$ok) return(min(-1e-6, r$margin))
    s <- r$s
    alpha <- c(s, a1 - s, a0 - s, 1 - a0 - a1 + s)
    if (any(alpha < -1e-10)) return(-1)
    alpha <- pmax(0, alpha); alpha <- alpha / sum(alpha)
    B_alpha <- matrix(0, nrow = 16, ncol = 4)
    for (i in 1:4) for (j in 1:4) B_alpha[i + 4L * (j - 1L), j] <- alpha[i]
    M_sub <- canon_M[cut_rows, , drop = FALSE]
    P_sub <- canon_P[cut_rows, , drop = FALSE]
    slope_t <- as.numeric(M_sub %*% (B_alpha %*% v_st))
    beta0 <- c(0, b1, b0, 1 - b0 - b1)
    slack <- as.numeric(P_sub %*% p) - as.numeric(M_sub %*% (B_alpha %*% beta0))
    t_lo <- max(0, b0 + b1 - 1); t_hi <- min(b0, b1)
    if (any(abs(slope_t) < 1e-13 & slack < -1e-10)) return(min(slack[abs(slope_t) < 1e-13]))
    if (any(slope_t > 1e-13)) t_hi <- min(t_hi, slack[slope_t > 1e-13] / slope_t[slope_t > 1e-13])
    if (any(slope_t < -1e-13)) t_lo <- max(t_lo, slack[slope_t < -1e-13] / slope_t[slope_t < -1e-13])
    if (t_lo > t_hi + 1e-10) return(t_hi - t_lo)
    t_mid <- 0.5 * (max(0, min(t_lo, t_hi)) + min(1, max(t_lo, t_hi)))
    beta <- pmax(0, c(t_mid, b1 - t_mid, b0 - t_mid, 1 - b0 - b1 + t_mid))
    beta <- beta / sum(beta)
    -max(as.numeric(M_sub %*% as.numeric(outer(alpha, beta))) - as.numeric(P_sub %*% p))
  }
  corners <- as.matrix(expand.grid(c(0,1), c(0,1), c(0,1), c(0,1)))
  for (i in 1:nrow(corners)) if (eval_u(corners[i, ]) >= -1e-9) return(TRUE)
  if (eval_u(c(0.5, 0.5, 0.5, 0.5)) >= -1e-9) return(TRUE)
  for (r in 1:n_restarts) {
    fit <- optim(runif(4), function(u) -eval_u(u) + 10 * sum(pmax(0, -u) + pmax(0, u - 1)),
                 method = "Nelder-Mead", control = list(maxit = 200))
    if (eval_u(fit$par) >= -1e-9) return(TRUE)
  }
  FALSE
}

cat("\n=== Exact 4D verification on the 6 non-O7 gaps ===\n")
for (nm in non_o7) {
  ok_all <- uc_4d_verified(gaps[[nm]], n_restarts = 25L)
  ok_14  <- uc_4d_verified(gaps[[nm]], n_restarts = 25L, cut_rows = which(oid %in% c(1L, 14L)))
  ok_1   <- uc_4d_verified(gaps[[nm]], n_restarts = 25L, cut_rows = which(oid == 1L))
  cat(sprintf("  %-6s: all_204=%s, O1_only=%s, O1_O14=%s\n", nm, ok_all, ok_1, ok_14))
}

cat("\n=== Exact 4D check of {O1, O7, O14} (40 cuts) on ALL 28 gaps ===\n")
rows_40 <- which(oid %in% c(1L, 7L, 14L))
res_40 <- sapply(gaps, function(p) uc_4d_verified(p, n_restarts = 20L, cut_rows = rows_40))
cat("Caught by {O1, O7, O14} (40 cuts) via exact 4D:", sum(!res_40), "/", length(gaps), "\n")
if (any(res_40)) cat("Missed:", paste(names(gaps)[res_40], collapse=","), "\n")
