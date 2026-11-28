# Step 2e:
# 1) Test exact polynomial inequalities extracted from k=159 ({1,7}) & {1,24}
#    against BOTH the 28-gap benchmark AND 5,000 genuine UC distributions (zero false rejections!)
# 2) Extract the IIS for g300 and g976 (the 2 gaps needing coupled orbits beyond {1..24 \ {2,3,4,6,8,12,13,17,18,19,20,21,22}})
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/30_step1_pure_algebraic_st.R")

perm_p_from_xyz <- function(fx, fy, fz, swap_yz) {
  p <- integer(8)
  for (x in 0:1) for (y in 0:1) for (z in 0:1) {
    nx <- if (fx) 1L - x else x; ny <- if (fy) 1L - y else y; nz <- if (fz) 1L - z else z
    if (swap_yz) { tmp <- ny; ny <- nz; nz <- tmp }
    p[idx_xyz(x, y, z)] <- idx_xyz(nx, ny, nz)
  }; p
}
perm_rf <- function(fx, flip_val) {
  p <- integer(4)
  for (i in 1:4) {
    b0 <- rf_pairs$b0[i]; b1 <- rf_pairs$b1[i]
    if (fx) { tmp <- b0; b0 <- b1; b1 <- tmp }
    if (flip_val) { b0 <- 1L - b0; b1 <- 1L - b1 }
    p[i] <- 1L + b0 + 2L * b1
  }; p
}
perm_M_from <- function(fx, fy, fz, swap_yz) {
  pz <- perm_rf(fx, fz); py <- perm_rf(fx, fy); p <- integer(16)
  for (i in 1:4) for (j in 1:4) {
    ni <- if (swap_yz) py[j] else pz[i]; nj <- if (swap_yz) pz[i] else py[j]
    p[i + 4L * (j - 1L)] <- ni + 4L * (nj - 1L)
  }; p
}
sym_perms <- list()
for (fx in c(F,T)) for (fy in c(F,T)) for (fz in c(F,T)) for (sw in c(F,T))
  sym_perms[[length(sym_perms) + 1L]] <- list(pp = perm_p_from_xyz(fx, fy, fz, sw), pm = perm_M_from(fx, fy, fz, sw))
keys_canon <- sapply(1:nrow(canon_P), function(k) paste(c(canon_P[k, ], canon_M[k, ]), collapse = ","))
oid <- integer(nrow(canon_P))
for (k in 1:nrow(canon_P)) {
  if (oid[k] != 0L) next
  mems <- sort(unique(na.omit(sapply(sym_perms, function(g)
    match(paste(c(canon_P[k, ][order(g$pp)], canon_M[k, ][order(g$pm)]), collapse = ","), keys_canon)))))
  oid[mems] <- max(oid) + 1L
}

# Exact sufficient condition from k=159 5-cut {1, 7}:
# Recall: if (p101 > 1/2), then (1-a1)*b1 >= p101 => b1 >= p101 > 1/2 AND 1-a1 >= p101 => a1 <= 1 - p101 < 1/2!
# In that regime:
#   - `a0 + a1 <= 1` fails ONLY if `a0_max >= 1 - a1`, i.e. if `(1 - a1)*(1 - b1) <= U141`.
#     Notice min_{a1, b1} (1 - a1)*(1 - b1) over Evans(1):
#     Since 1 - a1 >= p101 / b1 and a1*(1-b1) >= p110 => 1 - b1 >= p110 / a1:
#     Actually, check exact upper bound on (a0_max, b0_max) in pure closed form:
#     Wait: if U141 < (1 - a1_max)*(1 - b1_max)? No: min over Evans(1) of (1-a1)*(1-b1)!
#     Wait: when is (1-a1)*(1-b1) MINIMIZED on {(a1,b1): a1*(1-b1)>=p110, (1-a1)*b1>=p101}?
#     Take b1 as large as possible (= b1_hi) and a1 as large as possible (= 1 - p101 / b1_hi)!
#     At b1 = b1_hi, 1 - b1_hi = p110 / a1_max? Yes! At the right endpoint of Evans(1),
#     a1 = a1_hi = 1 - p101 / b1_hi AND a1 = p110 / (1 - b1_hi)!
#     WAIT A SECOND: (1-a1)*(1-b1) is minimized at a1 = 1 - p101/b1, giving (p101/b1)*(1-b1),
#     which decreases with b1 -> minimized at b1 = b1_hi!
#     AND a1*b1 is minimized at a1 = p110/(1-b1), giving p110*b1/(1-b1),
#     which increases with b1 -> minimized at b1 = b1_lo!
#     SO:
#       1) If U141 < p101 * (1 - b1_hi) / b1_hi, then `a0 + a1 <= 1` is GUARANTEED for ALL Evans(1) (a1, b1)!
#       2) If U143 < p110 * b1_lo / (1 - b1_lo), then `b0 <= b1` is GUARANTEED for ALL Evans(1) (a1, b1)!
#       AND when BOTH hold AND p101 > 1/2, the 5-cut system collapses EXACTLY to:
#         U141 * U143 >= p000 * p110   (wait: max a1*(1-b1) >= p110, wait: is a1*(1-b1) MINIMIZED at p110, yes! Wait:
#         we need EXISTS (a1, b1) s.t. U141*U143 >= p000 * a1*(1-b1) >= p000 * p110 — wait:
#         actually max_{Evans(1)} (1/(a1*(1-b1))) = 1 / min_{Evans(1)} (a1*(1-b1)) = 1 / p110!!
#         BECAUSE a1*(1-b1) CAN REACH p110 whenever we pick a1 = p110 / (1 - b1)!
#         Wait: let's check whether U141 * U143 >= p000 * p110 is BOTH NECESSARY AND SUFFICIENT when (1) and (2) hold!)
# Let's test this exact closed-form inequality on ALL 5,000 genuine random UC distributions AND our 28 gaps!

k159_explicit_poly_ok <- function(p) {
  p000 <- p[idx_xyz(0L,0L,0L)]; p110 <- p[idx_xyz(1L,1L,0L)]; p101 <- p[idx_xyz(1L,0L,1L)]
  if (p101 <= 0.5 || p000 <= 0 || p110 <= 0) return(TRUE)
  U141 <- p000 + p[idx_xyz(0L,1L,0L)] + p[idx_xyz(1L,0L,0L)] + p[idx_xyz(1L,1L,1L)]
  U143 <- p000 + p[idx_xyz(0L,0L,1L)] + p[idx_xyz(1L,0L,0L)] + p[idx_xyz(1L,1L,1L)]
  disc <- (1 - p110 + p101)^2 - 4 * p101
  if (disc < 0) return(FALSE)
  b1_lo <- (1 - p110 + p101 - sqrt(disc)) / 2
  b1_hi <- (1 - p110 + p101 + sqrt(disc)) / 2
  cond1 <- (U141 * b1_hi < p101 * (1 - b1_hi))
  cond2 <- (U143 * (1 - b1_lo) < p110 * b1_lo)
  if (cond1 && cond2) {
    return(U141 * U143 >= p000 * p110 - 1e-12)
  }
  TRUE
}

k159_poly_sym_ok <- function(p) {
  for (g in sym_perms) if (!k159_explicit_poly_ok(p[g$pp])) return(FALSE)
  TRUE
}

# Verify ZERO false rejections on 5,000 true random UC distributions!
set.seed(1234)
n_false <- 0L
for (i in 1:5000) {
  al <- rgamma(4, 0.2); al <- al / sum(al)
  be <- rgamma(4, 0.2); be <- be / sum(be)
  q_vec <- runif(16)
  r_vec <- numeric(32)
  col <- 0L
  for (iz in 1:4) for (iy in 1:4) {
    m <- al[iz] * be[iy]
    idx_pair <- iz + 4L * (iy - 1L)
    r_vec[2L * idx_pair - 1L] <- m * q_vec[idx_pair]
    r_vec[2L * idx_pair]      <- m * (1 - q_vec[idx_pair])
  }
  p <- as.numeric(mats$T %*% r_vec)
  if (!k159_poly_sym_ok(p)) n_false <- n_false + 1L
}
cat("\n=== Explicit polynomial rule k159_poly_sym_ok on 5,000 true sparse UC draws ===\n")
cat("False rejections:", n_false, "/ 5000\n")

# Test on the 28 strong gaps!
set.seed(999)
draws <- lapply(1:1000, function(k) { p <- rgamma(8, 0.12); p / sum(p) })
# Load lp functions quickly to reconstruct the exact 28 strong gaps:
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
  for (r in 1:(length(seeds) + 25L)) {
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

gaps <- list(
  anti_40_50 = c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0),
  p_diag = { q <- c(0.113468, 0.030549, 3e-06, 0, 6.3e-05, 6e-06, 0.221597, 0.634314); q / sum(q) }
)
for (k in seq_along(draws)) {
  p <- draws[[k]]
  if (evans_ok(p) && is_infeas(p, 1:204, 1e-4)) gaps[[paste0("g", k)]] <- p
}
hits_poly <- sapply(gaps, function(p) !k159_poly_sym_ok(p))
cat("Closed-form polynomial rule k159_poly_sym_ok caught on 28 gaps:", sum(hits_poly), "/ 28\n")
cat("Caught gaps:", paste(names(gaps)[hits_poly], collapse=", "), "\n")

# Inspect g300 and g976 (the 2 gaps missed by 104 decoupled cuts)
p_names <- character(8)
for (x in 0:1) for (y in 0:1) for (z in 0:1) p_names[idx_xyz(x,y,z)] <- sprintf("p%d%d%d", x, y, z)
for (nm in c("g300", "g976")) {
  if (!is.null(gaps[[nm]])) {
    cat(sprintf("\n=== %s ===\n", nm))
    print(setNames(round(gaps[[nm]], 5), p_names))
  }
}
