# Option A Step 13: Exact 4D+2D (a0, a1, b0, b1 -> exact s,t feasibility) global solver
# to bypass Alt-LP coordinate-descent saddle points and verify m1..m4 + active orbits!
suppressPackageStartupMessages({
  library(lpSolve)
})
source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/04_optionA_canonical_orbits_and_2D.R")

v_st <- c(1, -1, -1, 1)

# Given (p, a0, a1, b0, b1) and a subset of cut_rows:
# Exact check whether there exists s in [s_lo, s_hi] and t in [t_lo, t_hi]
# satisfying all cut_rows. Returns max_{s} min(t_hi(s) - t_lo(s), ...)!
# Wait: even better, for fixed (a0, a1, b0, b1, s) we get EXACT interval [t_lo(s), t_hi(s)]
# and any s-only constraints (slope_t == 0) constrain s directly!
# To evaluate exact feasibility over s for fixed (a0, a1, b0, b1):
# Notice every slope_t(s) is linear in s, and slack0(s) is linear in s,
# so t_lo(s) and t_hi(s) are piecewise rational-linear with breakpoints where:
#   (a) slope_t_k(s) = 0, or
#   (b) two linear fractions intersect (at most quadratic in s -> <= 2 roots)!
# Even faster for optimization: evaluate on a 41-point grid + refine around the max with optimize()!
exact_st_margin <- function(p, a0, a1, b0, b1, cut_rows = seq_len(nrow(canon_P))) {
  s_lo <- max(0, a0 + a1 - 1)
  s_hi <- min(a0, a1)
  t_lo0 <- max(0, b0 + b1 - 1)
  t_hi0 <- min(b0, b1)
  if (s_lo > s_hi + 1e-14 || t_lo0 > t_hi0 + 1e-14) return(-1)

  M_sub <- canon_M[cut_rows, , drop = FALSE]
  lhs_p <- as.numeric(canon_P[cut_rows, , drop = FALSE] %*% p)

  alpha0 <- c(0, a1, a0, 1 - a0 - a1)
  beta0  <- c(0, b1, b0, 1 - b0 - b1)

  # Precompute A0 + B0*s + (C0 + D0*s)*t <= lhs_p
  A0 <- as.numeric(M_sub %*% as.numeric(outer(alpha0, beta0)))
  B0 <- as.numeric(M_sub %*% as.numeric(outer(v_st, beta0)))
  C0 <- as.numeric(M_sub %*% as.numeric(outer(alpha0, v_st)))
  D0 <- as.numeric(M_sub %*% as.numeric(outer(v_st, v_st)))

  eval_s <- function(s) {
    slack_t0 <- lhs_p - (A0 + B0 * s)
    slope_t  <- C0 + D0 * s
    t_lo <- t_lo0; t_hi <- t_hi0
    s_only_margin <- Inf
    for (k in seq_along(slope_t)) {
      sl <- slope_t[k]
      if (abs(sl) < 1e-13) {
        s_only_margin <- min(s_only_margin, slack_t0[k])
      } else if (sl > 0) {
        t_hi <- min(t_hi, slack_t0[k] / sl)
      } else {
        t_lo <- max(t_lo, slack_t0[k] / sl)
      }
    }
    min(s_only_margin, t_hi - t_lo)
  }

  ss <- seq(s_lo, s_hi, length.out = 51)
  vals <- vapply(ss, eval_s, numeric(1))
  best_i <- which.max(vals)
  lo2 <- ss[max(1L, best_i - 1L)]
  hi2 <- ss[min(length(ss), best_i + 1L)]
  if (hi2 > lo2 + 1e-14) {
    opt <- optimize(eval_s, interval = c(lo2, hi2), maximum = TRUE)
    max(vals[best_i], opt$objective)
  } else {
    vals[best_i]
  }
}

# Wait: we can ALSO check exact feasibility via bilinear 2D (s,t) -> NO!
# Even simpler: check m1..m4 with joint 6D Nelder-Mead + BFGS directly on max_viol(alpha, beta)
# initialized from uc_altlp_exact's solution!
check_joint_6d <- function(p, cut_rows = seq_len(nrow(canon_P)), n_restarts = 40L) {
  # Parameterize (a0, a1, u_s, b0, b1, u_t) in [0,1]^6 via sigmoid
  # where s = s_lo + u_s * (s_hi - s_lo), t = t_lo + u_t * (t_hi - t_lo)
  M_sub <- canon_M[cut_rows, , drop = FALSE]
  lhs_p <- as.numeric(canon_P[cut_rows, , drop = FALSE] %*% p)

  eval_ab <- function(a0, a1, s, b0, b1, t) {
    alpha <- c(s, a1 - s, a0 - s, 1 - a0 - a1 + s)
    beta  <- c(t, b1 - t, b0 - t, 1 - b0 - b1 + t)
    if (any(alpha < -1e-12) || any(beta < -1e-12)) return(1)
    M_vec <- as.numeric(outer(alpha, beta))
    max(as.numeric(M_sub %*% M_vec) - lhs_p)
  }

  obj6 <- function(par) {
    u <- 1 / (1 + exp(-pmin(20, pmax(-20, par))))
    a0 <- u[1]; a1 <- u[2]; b0 <- u[4]; b1 <- u[5]
    s <- max(0, a0 + a1 - 1) + u[3] * (min(a0, a1) - max(0, a0 + a1 - 1))
    t <- max(0, b0 + b1 - 1) + u[6] * (min(b0, b1) - max(0, b0 + b1 - 1))
    eval_ab(a0, a1, s, b0, b1, t)
  }

  best <- Inf
  for (r in 1:n_restarts) {
    par0 <- if (r == 1) rep(0, 6) else rnorm(6, 0, 2.5)
    fit <- optim(par0, obj6, method = "Nelder-Mead", control = list(maxit = 1000))
    if (fit$value < best) best <- fit$value
    if (best <= 1e-10) break
  }
  best
}

missed_pts <- list(
  m1 = c(0, 0, 0.7046, 0.001, 0.0023, 0.2896, 0.0012, 0.0012),
  m2 = c(1e-04, 0, 0, 0.0297, 0.0013, 4e-04, 0.9684, 1e-04),
  m3 = c(0.0068, 4e-04, 3e-04, 0, 0.0346, 0, 0, 0.9578),
  m4 = c(0.7046, 0, 0, 0.2888, 0.0017, 0.0048, 2e-04, 0),
  anti_40_50 = c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
)

# Wait: also evaluate exact_st_margin at the Alt-LP marginals for m1..m4!
cat("\n=== Checking m1..m4 with joint 6D optimization & exact (s,t) sweep ===\n")
for (nm in names(missed_pts)) {
  p <- missed_pts[[nm]]; p <- p / sum(p)
  # Get Alt-LP solution first:
  # Run Alt-LP with vertex seeds:
  res <- uc_altlp(p, n_restarts = 40L)
  a <- res$alpha; b <- res$beta
  a0 <- a[1] + a[3]; a1 <- a[1] + a[2]
  b0 <- b[1] + b[3]; b1 <- b[1] + b[2]
  m_st <- exact_st_margin(p, a0, a1, b0, b1)
  v_6d <- check_joint_6d(p, n_restarts = 30L)
  cat(sprintf("%-10s | AltLP_L1=%.8f | st_margin_at_AltLP=%.8f | joint6D_viol=%.8f\n",
              nm, res$min_l1, m_st, v_6d))
}
