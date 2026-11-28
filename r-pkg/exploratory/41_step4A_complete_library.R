# NOTE (superseded): membership/coverage conclusions in this exploratory script rest on a
# heuristic search. Certified results: inst/scripts/certify_benchmarks.R. See exploratory/EXPLORATORY.md.
# Step 4A (R track): Fixed 30-gap benchmark matching R/35 + pure p-only rules!
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/30_step1_pure_algebraic_st.R")

# True UC test generator (5,000 sparse draws)
set.seed(123)
uc_draws <- replicate(5000, {
  al <- rgamma(4, 0.2); al <- al / sum(al)
  be <- rgamma(4, 0.2); be <- be / sum(be)
  px_mat <- matrix(runif(16), 4, 4)
  p_true <- numeric(8)
  for (rz in 1:4) for (ry in 1:4) {
    m <- al[rz] * be[ry]
    px0 <- px_mat[rz, ry]
    p_true[idx_xyz(0, rf_pairs$b0[ry], rf_pairs$b0[rz])] <- p_true[idx_xyz(0, rf_pairs$b0[ry], rf_pairs$b0[rz])] + px0 * m
    p_true[idx_xyz(1, rf_pairs$b1[ry], rf_pairs$b1[rz])] <- p_true[idx_xyz(1, rf_pairs$b1[ry], rf_pairs$b1[rz])] + (1 - px0) * m
  }
  p_true
}, simplify = FALSE)

# Exact gap benchmark from R/35
evans_ok <- function(p) {
  for (xi in 0:1) {
    p00 <- p[idx_xyz(xi,0L,0L)]; p01 <- p[idx_xyz(xi,0L,1L)]; p10 <- p[idx_xyz(xi,1L,0L)]; p11 <- p[idx_xyz(xi,1L,1L)]
    lo <- p00+p01; hi <- 1-p10-p11; d1 <- (1+p00-p11)^2-4*p00; d2 <- (1+p01-p10)^2-4*p01
    if (lo > hi || d1 < 0 || d2 < 0) return(FALSE)
    if (min(hi, ((1+p00-p11)+sqrt(d1))/2, ((1+p01-p10)+sqrt(d2))/2) <
        max(lo, ((1+p00-p11)-sqrt(d1))/2, ((1+p01-p10)-sqrt(d2))/2)) return(FALSE)
  }; TRUE
}
lp_cuts_given_beta <- function(p, beta, cut_rows) {
  B_beta <- matrix(0, nrow = 16, ncol = 4)
  for (i in 1:4) for (j in 1:4) B_beta[i + 4L * (j - 1L), i] <- beta[j]
  A_sub <- canon_M[cut_rows, , drop = FALSE] %*% B_beta
  rhs_sub <- as.numeric(canon_P[cut_rows, , drop = FALSE] %*% p)
  con <- rbind(cbind(A_sub, -1), c(rep(1, 4), 0))
  res <- lp("min", c(0, 0, 0, 0, 1), con, c(rep("<=", length(cut_rows)), "="), c(rhs_sub, 1))
  if (res$status != 0L) return(NULL)
  alpha <- res$solution[1:4]
  if (abs(sum(alpha) - 1) > 1e-7) return(NULL)
  list(viol = max(as.numeric(canon_M[cut_rows, , drop = FALSE] %*% as.numeric(outer(alpha, beta))) - rhs_sub), alpha = alpha)
}
lp_cuts_given_alpha <- function(p, alpha, cut_rows) {
  A_alpha <- matrix(0, nrow = 16, ncol = 4)
  for (i in 1:4) for (j in 1:4) A_alpha[i + 4L * (j - 1L), j] <- alpha[i]
  A_sub <- canon_M[cut_rows, , drop = FALSE] %*% A_alpha
  rhs_sub <- as.numeric(canon_P[cut_rows, , drop = FALSE] %*% p)
  con <- rbind(cbind(A_sub, -1), c(rep(1, 4), 0))
  res <- lp("min", c(0, 0, 0, 0, 1), con, c(rep("<=", length(cut_rows)), "="), c(rhs_sub, 1))
  if (res$status != 0L) return(NULL)
  beta <- res$solution[1:4]
  if (abs(sum(beta) - 1) > 1e-7) return(NULL)
  list(viol = max(as.numeric(canon_M[cut_rows, , drop = FALSE] %*% as.numeric(outer(alpha, beta))) - rhs_sub), beta = beta)
}
is_infeas <- function(p, cut_rows, thresh = 1e-5) {
  seeds <- list(c(1,0,0,0), c(0,1,0,0), c(0,0,1,0), c(0,0,0,1),
                c(0.5,0.5,0,0), c(0.5,0,0.5,0), c(0.5,0,0,0.5),
                c(0,0.5,0.5,0), c(0,0.5,0,0.5), c(0,0,0.5,0.5), c(0.25,0.25,0.25,0.25))
  best_v <- Inf
  for (r in 1:(length(seeds) + 30L)) {
    beta <- if (r <= length(seeds)) seeds[[r]] else { b <- rgamma(4, 0.25); b / sum(b) }
    prev <- Inf
    for (it in 1:35) {
      s1 <- lp_cuts_given_beta(p, beta, cut_rows); if (is.null(s1)) break
      alpha <- s1$alpha; if (s1$viol < best_v) best_v <- s1$viol
      s2 <- lp_cuts_given_alpha(p, alpha, cut_rows); if (is.null(s2)) break
      beta <- s2$beta; if (s2$viol < best_v) best_v <- s2$viol
      if (best_v <= thresh || abs(prev - s2$viol) <= 1e-12) break
      prev <- s2$viol
    }
    if (best_v <= thresh) return(FALSE)
  }
  TRUE
}

set.seed(999)
draws <- lapply(1:1000, function(k) { p <- rgamma(8, 0.12); p / sum(p) })
gaps <- list(
  anti_40_50 = c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0),
  p_diag = { q <- c(0.113468, 0.030549, 3e-06, 0, 6.3e-05, 6e-06, 0.221597, 0.634314); q / sum(q) }
)
for (k in seq_along(draws)) {
  p <- draws[[k]]
  if (evans_ok(p) && is_infeas(p, 1:204, 1e-4)) gaps[[paste0("g", k)]] <- p
}
cat("=== Benchmark size:", length(gaps), "strong gaps ===\n")

# Symmetries
perm_p_list <- list()
for (fx in c(F,T)) for (fy in c(F,T)) for (fz in c(F,T)) for (sw in c(F,T)) {
  pp <- integer(8)
  for (x in 0:1) for (y in 0:1) for (z in 0:1) {
    nx <- if (fx) 1L-x else x; ny <- if (fy) 1L-y else y; nz <- if (fz) 1L-z else z
    if (sw) { tmp <- ny; ny <- nz; nz <- tmp }
    pp[idx_xyz(x,y,z)] <- idx_xyz(nx,ny,nz)
  }
  perm_p_list[[length(perm_p_list)+1L]] <- pp
}
sym_violates <- function(p, rule_fn) any(sapply(perm_p_list, function(pp) rule_fn(p[order(pp)])))

# Rule 1: k159_poly (sqrt-free Lean theorem uc_k159_poly)
rule_k159_poly <- function(p) {
  p000 <- p[idx_xyz(0,0,0)]; p100 <- p[idx_xyz(1,0,0)]
  p010 <- p[idx_xyz(0,1,0)]; p110 <- p[idx_xyz(1,1,0)]
  p001 <- p[idx_xyz(0,0,1)]; p101 <- p[idx_xyz(1,0,1)]
  p111 <- p[idx_xyz(1,1,1)]
  U141 <- p000 + p010 + p100 + p111
  U143 <- p000 + p001 + p100 + p111
  if (p101 > 0.5 && p110 > 0 &&
      U141 * (1 - p101) < p101 * p110 - 1e-12 &&
      U143 * (1 - p101) < p101 * p110 - 1e-12)
    return(p000 * p110 > U141 * U143 + 1e-12)
  FALSE
}

# Rule 2: k159_exact (full quadratic range on a1, b1 — 0 latent params!)
rule_k159_exact <- function(p) {
  p000 <- p[idx_xyz(0,0,0)]; p100 <- p[idx_xyz(1,0,0)]
  p010 <- p[idx_xyz(0,1,0)]; p110 <- p[idx_xyz(1,1,0)]
  p001 <- p[idx_xyz(0,0,1)]; p101 <- p[idx_xyz(1,0,1)]
  p111 <- p[idx_xyz(1,1,1)]
  if (p101 <= 0.5 || p110 <= 0) return(FALSE)
  D <- (1 + p110 - p101)^2 - 4 * p110
  if (D < 0) return(TRUE)
  a1_lo <- (1 + p110 - p101 - sqrt(D)) / 2
  a1_hi <- (1 + p110 - p101 + sqrt(D)) / 2
  b1_lo <- p101 / (1 - a1_lo)
  b1_hi <- 1 - p110 / a1_hi
  U141 <- p000 + p010 + p100 + p111
  U143 <- p000 + p001 + p100 + p111
  if (U141 < (1 - a1_hi) * (1 - b1_hi) - 1e-12 && U143 < a1_lo * b1_lo - 1e-12)
    return(p000 * p110 > U141 * U143 + 1e-12)
  FALSE
}

# Rule 3: Pure p-only {1, 24} general epsilon >= 0 polynomial bound!
# Look at Orbit 24 + Evans:
#   sum_r alpha(r) beta(r) <= E_diag := p000 + p011 + p100 + p111
#   Look at the two orthogonal marginals:
#     alpha01 + alpha00 = a0,  alpha10 + alpha11 = 1 - a0
#     Wait: in the {010, 001, 110, 101} orientation,
#     when E_diag == 0, a0 = b0 ? No, look at R/17:
#     In R/17, (p010, p001, p110, p101) = (a, b, c, d):
#       When E_diag = 0, s=0, a0 = 1 (or 0) etc. Wait:
#       In general (any E_diag >= 0), check:
#       Wait: what is the EXACT {1, 24} p-only check when we minimize sum_r alpha(r) beta(r) over (s, t)?
#       Wait: sum_r alpha(r) beta(r) =
#         s*t + (a1-s)*(b1-t) + (a0-s)*(b0-t) + (1-a0-a1+s)*(1-b0-b1+t)!
#       Notice for ANY fixed (a0, a1, b0, b1), that is BILINEAR in (s, t),
#       and its minimum over s in [max(0, a0+a1-1), min(a0, a1)], t in [max(0, b0+b1-1), min(b0, b1)]
#       ALWAYS occurs at one of the 4 corners (s_lo/hi, t_lo/hi)!
#       AND for a0*(1-b0)>=p010, (1-a0)*b0>=p001, a1*(1-b1)>=p110, (1-a1)*b1>=p101:
#       Wait: at s=0, t=1-b0-b1? No! If a0+a1 <= 1 (say a0=0.9, a1=0.1, s=0) and b0+b1=1 (t=0):
#       alpha = (0, 0.1, 0.9, 0), beta = (0, 0.5, 0.5, 0) -> sum = 0.05 + 0.45 = 0.50!
#       Instead take beta = (0, 0.5, 0.5, 0) vs alpha = (0, 0.9, 0.1, 0):
#       Wait: (a0=0.1, b0=0.9) is NOT feasible for p010=0.40 because a0*(1-b0) = 0.01 < 0.40!
#       When p010 > 0 & p001 > 0 & p010 + p001 > 0.5:
#         Actually check: if p010 > p001, then a0 > b0 (if a0=0.5+d, b0=0.5-d),Wait:
#         On anti_40_50: p010=0.40, p001=0.50, p110=0.05, p101=0.05.
#         Wait: on anti_40_50, why did E_diag=0 fail? Because a0+b0=1 & a1+b1=1 forces a0/b0 = 4/5 or 5/4? No, forces a0=b1 & b0=a1!
#         In fact, let's check our {1, 24} 2-cut + Evans test directly in 2D (or exact 1D/analytic bound)!

# Rule 4: Pure p-only k159_4branch (handles ALL 4 signs of (2*a1-1, 2*b1-1) without assuming p101 > 0.5!)
# Wait: check c_k159_lean and c_k159_ex FIRST!
c_k159_lean <- sapply(gaps, function(p) sym_violates(p, rule_k159_poly))
c_k159_ex   <- sapply(gaps, function(p) sym_violates(p, rule_k159_exact))
cat(sprintf("k159_poly_lean: %d / %d  (%s)\n", sum(c_k159_lean), length(gaps), paste(names(gaps)[c_k159_lean], collapse=",")))
cat(sprintf("k159_exact    : %d / %d  (%s)\n", sum(c_k159_ex), length(gaps), paste(names(gaps)[c_k159_ex], collapse=",")))

fr1 <- sum(sapply(uc_draws, function(p) sym_violates(p, rule_k159_poly)))
fr2 <- sum(sapply(uc_draws, function(p) sym_violates(p, rule_k159_exact)))
cat(sprintf("False rejections on 5,000 true UC draws: k159_poly_lean=%d, k159_exact=%d\n", fr1, fr2))
