# Step 2b:
# 1) Inspect Gap k=159, k=189, k=247 distributions & exact symbolic structure of their Orbit-7 IISs
# 2) Test closed-form symbolic elimination for {1, 24} (general eps >= 0) and {1, 7} (Gap k=159, k=247)
# 3) Benchmark 4D (a0, a1, b0, b1) solver wrapping exact_st_algebraic against AltLP across all 28 gaps
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/30_step1_pure_algebraic_st.R")

p_names <- character(8)
for (x in 0:1) for (y in 0:1) for (z in 0:1) p_names[idx_xyz(x,y,z)] <- sprintf("p%d%d%d", x, y, z)

# Grab gaps k=159, k=189, k=218, k=247 from seed 999
set.seed(999)
draws <- lapply(1:250, function(k) { p <- rgamma(8, 0.12); p / sum(p) })
for (k in c(159, 189, 218, 247)) {
  cat(sprintf("\nGap k=%d:\n", k))
  print(setNames(round(draws[[k]], 5), p_names))
}

# PART 1: Exact analytical check of Gap k=159's 5-cut {1, 7} IIS!
# Cuts:
#   99  (orb 1): a0 * b0 >= p000
#   127 (orb 1): a1 * (1 - b1) >= p110
#   176 (orb 1): (1 - a1) * b1 >= p101
#   141 (orb 7): min_s [s*b1 + (a0 - s)*(1 - b1)] <= U141 = p000 + p010 + p100 + p111
#   143 (orb 7): min_t [t*a1 + (b0 - t)*(1 - a1)] <= U143 = p000 + p001 + p100 + p111
# Notice:
#   min_s [s*b1 + (a0 - s)*(1 - b1)] over s in [max(0, a0+a1-1), min(a0, a1)]:
#     = a0*(1-b1) + (2*b1 - 1) * (if 2*b1-1 >= 0 then max(0, a0+a1-1) else min(a0, a1))
#   min_t [t*a1 + (b0 - t)*(1 - a1)] over t in [max(0, b0+b1-1), min(b0, b1)]:
#     = b0*(1-a1) + (2*a1 - 1) * (if 2*a1-1 >= 0 then max(0, b0+b1-1) else min(b0, b1))
# WAIT A SECOND! Look at a0 and b0 in this 5-cut system:
#   `a0` only needs to be >= p000 / b0, and increasing `a0` INCREASES LHS of 141 (`a0*(1-b1)` or `a0*b1` etc.)!
#   Wait: check the partial derivative of min_s[...] w.r.t. a0!
#   - At s = 0: d/da0 = 1 - b1 >= 0
#   - At s = a0 + a1 - 1: d/da0 = b1 >= 0
#   - At s = a0: d/da0 = b1 >= 0
#   - At s = a1: d/da0 = 1 - b1 >= 0!
#   IN EVERY SINGLE CASE, cut 141 is MONOTONE INCREASING in a0 (and cut 143 doesn't contain a0 at all)!
#   AND IN EVERY SINGLE CASE, cut 143 is MONOTONE INCREASING in b0 (and cut 141 doesn't contain b0 at all)!
#   THEREFORE, we can ELIMINATE a0 AND b0 INSTANTLY:
#     a0 = p000 / b0  and  b0 = p000 / a0? No: cut 99 says a0 * b0 >= p000!
#   Wait: if we fix (a1, b1), then:
#     141 gives an UPPER bound a0 <= A_max(a1, b1),
#     143 gives an UPPER bound b0 <= B_max(a1, b1),
#     and 99 says p000 <= a0 * b0 <= A_max(a1, b1) * B_max(a1, b1)!!
#   HOLD EVERYTHING!! IS THAT TRUE?!
#   Check if cut 141 depends on b0: NO!!
#   Check if cut 143 depends on a0: NO!!
#   SO FOR FIXED (a1, b1):
#     - max valid a0 <= min(1, ...) satisfying cut 141 is a function ONLY of (a1, b1)!
#     - max valid b0 <= min(1, ...) satisfying cut 143 is a function ONLY of (a1, b1)!
#     - AND cut 99 simply asks: A_max(a1, b1) * B_max(a1, b1) >= p000 !!
#   LET'S VERIFY THIS CLOSED-FORM ELIMINATION ON Gap k=159 RIGHT NOW!
check_k159_exact <- function(p) {
  p000 <- p[idx_xyz(0L,0L,0L)]; p110 <- p[idx_xyz(1L,1L,0L)]; p101 <- p[idx_xyz(1L,0L,1L)]
  U141 <- p000 + p[idx_xyz(0L,1L,0L)] + p[idx_xyz(1L,0L,0L)] + p[idx_xyz(1L,1L,1L)]
  U143 <- p000 + p[idx_xyz(0L,0L,1L)] + p[idx_xyz(1L,0L,0L)] + p[idx_xyz(1L,1L,1L)]
  # Find max a0 in [0,1] s.t. min_s [s*b1 + (a0-s)*(1-b1)] <= U141, for fixed (a1, b1):
  # Since f1(a0) is piecewise linear & monotone nondecreasing in a0, invert directly!
  eval_141 <- function(a0, a1, b1) {
    s <- if (2 * b1 - 1 >= 0) max(0, a0 + a1 - 1) else min(a0, a1)
    s * b1 + (a0 - s) * (1 - b1)
  }
  eval_143 <- function(b0, a1, b1) {
    t_val <- if (2 * a1 - 1 >= 0) max(0, b0 + b1 - 1) else min(b0, b1)
    t_val * a1 + (b0 - t_val) * (1 - a1)
  }
  # Evans(1) interval for b1: (1-a1)*b1 >= p101 and a1*(1-b1) >= p110
  disc <- (1 - p110 + p101)^2 - 4 * p101
  if (disc < 0) return(-1)
  b1_lo <- (1 - p110 + p101 - sqrt(disc)) / 2
  b1_hi <- (1 - p110 + p101 + sqrt(disc)) / 2
  best_gap <- -Inf
  for (b1 in seq(b1_lo + 1e-9, b1_hi - 1e-9, length.out = 200)) {
    a1_lo <- p110 / (1 - b1); a1_hi <- 1 - p101 / b1
    for (a1 in seq(a1_lo, a1_hi, length.out = 200)) {
      # Invert monotone f1(a0) <= U141 on [0, 1]
      a0_max <- if (eval_141(1, a1, b1) <= U141) 1 else {
        uniroot(function(a0) eval_141(a0, a1, b1) - U141, c(0, 1))$root
      }
      b0_max <- if (eval_143(1, a1, b1) <= U143) 1 else {
        uniroot(function(b0) eval_143(b0, a1, b1) - U143, c(0, 1))$root
      }
      g <- a0_max * b0_max - p000
      if (g > best_gap) best_gap <- g
    }
  }
  best_gap
}

cat("\n=== Closed-form (a0,b0,s,t)-eliminated test on Gap k=159 ===\n")
cat("k=159 analytical max(a0_max * b0_max - p000):", check_k159_exact(draws[[159]]), "\n")

# PART 2: Benchmark 4D solver wrapping exact_st_algebraic across 28 strong gaps + 50 feasible points!
# Parameterize (b0, b1) in their Evans intervals, and (a0, a1) in [p(x,1,0)/(1-bx), 1 - p(x,0,1)/bx]
# tightened by exact single-cell bounds!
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
  e0 <- ev_xi(0L); e1 <- ev_xi(1L)
  if (is.null(e0) || is.null(e1)) return(NULL)
  list(e0 = e0, e1 = e1)
}

uc_4d_exact_solve <- function(p, n_restarts = 20L) {
  bx <- evans_ab_boxes(p)
  if (is.null(bx)) return(list(ok = FALSE, margin = -1))
  e0 <- bx$e0; e1 <- bx$e1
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
    exact_st_algebraic(p, a0, a1, b0, b1)$margin
  }
  best_m <- -Inf
  # Helper to recover t and verify actual max cut violation when exact_st_algebraic says feasible!
  verify_st_cand <- function(a0, a1, b0, b1, s) {
    if (is.na(s)) return(-1)
    alpha <- c(s, a1 - s, a0 - s, 1 - a0 - a1 + s)
    if (any(alpha < -1e-11)) return(-1)
    alpha <- pmax(0, alpha); alpha <- alpha / sum(alpha)
    B_alpha <- matrix(0, nrow = 16, ncol = 4)
    for (i in 1:4) for (j in 1:4) B_alpha[i + 4L * (j - 1L), j] <- alpha[i]
    slope_t <- as.numeric(canon_M %*% (B_alpha %*% v_st))
    beta0 <- c(0, b1, b0, 1 - b0 - b1)
    rhs0 <- as.numeric(canon_M %*% (B_alpha %*% beta0))
    lhs_p <- as.numeric(canon_P %*% p)
    slack <- lhs_p - rhs0
    t_lo <- max(0, b0 + b1 - 1); t_hi <- min(b0, b1)
    if (any(abs(slope_t) < 1e-13 & slack < -1e-9)) return(min(slack[abs(slope_t) < 1e-13]))
    if (any(slope_t > 1e-13)) t_hi <- min(t_hi, slack[slope_t > 1e-13] / slope_t[slope_t > 1e-13])
    if (any(slope_t < -1e-13)) t_lo <- max(t_lo, slack[slope_t < -1e-13] / slope_t[slope_t < -1e-13])
    if (t_lo > t_hi + 1e-9) return(t_hi - t_lo)
    t_mid <- 0.5 * (max(0, min(t_lo, t_hi)) + min(1, max(t_lo, t_hi)))
    beta <- c(t_mid, b1 - t_mid, b0 - t_mid, 1 - b0 - b1 + t_mid)
    beta <- pmax(0, beta); beta <- beta / sum(beta)
    -max(as.numeric(canon_M %*% as.numeric(outer(alpha, beta))) - lhs_p)
  }
  eval_u_with_s <- function(u) {
    u <- pmin(1 - 1e-12, pmax(1e-12, u))
    b0 <- e0$b_lo + u[1] * (e0$b_hi - e0$b_lo)
    b1 <- e1$b_lo + u[2] * (e1$b_hi - e1$b_lo)
    a0_lo <- max(if (b0 > 1e-12) e0$p00 / b0 else 0, if (1 - b0 > 1e-12) e0$p10 / (1 - b0) else 0)
    a0_hi <- min(if (b0 > 1e-12) 1 - e0$p01 / b0 else 1, if (1 - b0 > 1e-12) 1 - e0$p11 / (1 - b0) else 1)
    a1_lo <- max(if (b1 > 1e-12) e1$p00 / b1 else 0, if (1 - b1 > 1e-12) e1$p10 / (1 - b1) else 0)
    a1_hi <- min(if (b1 > 1e-12) 1 - e1$p01 / b1 else 1, if (1 - b1 > 1e-12) 1 - e1$p11 / (1 - b1) else 1)
    if (a0_lo > a0_hi + 1e-12 || a1_lo > a1_hi + 1e-12) return(list(ok = FALSE, margin = -1))
    a0 <- a0_lo + u[3] * max(0, a0_hi - a0_lo)
    a1 <- a1_lo + u[4] * max(0, a1_hi - a1_lo)
    r <- exact_st_algebraic(p, a0, a1, b0, b1, tol = 1e-12)
    if (r$ok) {
      vm <- verify_st_cand(a0, a1, b0, b1, r$s)
      return(list(ok = (vm >= -1e-9), margin = vm))
    }
    list(ok = FALSE, margin = r$margin)
  }
  starts <- list(c(0.5, 0.5, 0.5, 0.5), c(0,0,0,0), c(1,1,1,1), c(0,1,0,1), c(1,0,1,0))
  for (r in 1:n_restarts) {
    u0 <- if (r <= length(starts)) starts[[r]] else runif(4)
    res0 <- eval_u_with_s(u0)
    if (res0$margin > best_m) best_m <- res0$margin
    if (res0$ok) return(list(ok = TRUE, margin = best_m))
    fit <- optim(u0, function(u) -eval_u(1 / (1 + exp(-u))), method = "Nelder-Mead", control = list(maxit = 180))
    res_f <- eval_u_with_s(1 / (1 + exp(-fit$par)))
    if (res_f$margin > best_m) best_m <- res_f$margin
    if (res_f$ok) return(list(ok = TRUE, margin = best_m))
  }
  list(ok = FALSE, margin = best_m)
}

cat("\n=== Benchmarking 4D exact_st_algebraic solver ===\n")
p4050 <- c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0)
p4545 <- c(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
p_diag <- c(0.113468, 0.030549, 3e-06, 0, 6.3e-05, 6e-06, 0.221597, 0.634314); p_diag <- p_diag / sum(p_diag)
t0 <- proc.time()
cat("anti_45_45:", uc_4d_exact_solve(p4545, 10L)$ok, "\n")
cat("anti_40_50:", uc_4d_exact_solve(p4050, 12L)$ok, "margin=", uc_4d_exact_solve(p4050, 12L)$margin, "\n")
cat("p_diag    :", uc_4d_exact_solve(p_diag, 12L)$ok, "margin=", uc_4d_exact_solve(p_diag, 12L)$margin, "\n")
cat("k=159     :", uc_4d_exact_solve(draws[[159]], 12L)$ok, "margin=", uc_4d_exact_solve(draws[[159]], 12L)$margin, "\n")
cat("Elapsed (4 solves):", (proc.time()-t0)[3], "sec\n")
