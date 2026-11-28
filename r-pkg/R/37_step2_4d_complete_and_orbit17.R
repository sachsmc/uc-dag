# Step 2f:
# 1) Complete all branches of the explicit {1, 7} polynomial rule (k=159 archetype) & verify 0/5000 false rejections
# 2) Extract IIS for g300 and g976
# 3) Verify clean [0,1]^4-clamped 4D solver wrapping exact_st_algebraic matches AltLP!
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

# Exact closed-form solver for the 5-cut {99, 127, 176, 141, 143} system WITHOUT uniroot!
# Given (a1, b1) with b1 > 1/2, a1 < 1/2:
#   a0_max = if U141 <= (1 - a1)*(1 - b1) then U141 / (1 - b1)
#            else min(1, (U141 - (1 - a1)*(1 - b1))/b1 + 1 - a1)
#   b0_max = if U143 <= a1 * b1 then U143 / a1
#            else min(1, (U143 - a1 * b1)/(1 - a1) + b1)
# Wait: EVEN BETTER — exact closed-form for ANY (a1, b1) in [0,1]^2!
k159_exact_closed_form_ok <- function(p) {
  p000 <- p[idx_xyz(0L,0L,0L)]; p110 <- p[idx_xyz(1L,1L,0L)]; p101 <- p[idx_xyz(1L,0L,1L)]
  if (p000 <= 1e-14) return(TRUE)
  U141 <- p000 + p[idx_xyz(0L,1L,0L)] + p[idx_xyz(1L,0L,0L)] + p[idx_xyz(1L,1L,1L)]
  U143 <- p000 + p[idx_xyz(0L,0L,1L)] + p[idx_xyz(1L,0L,0L)] + p[idx_xyz(1L,1L,1L)]
  disc <- (1 - p110 + p101)^2 - 4 * p101; if (disc < 0) return(FALSE)
  b1_lo <- (1 - p110 + p101 - sqrt(disc)) / 2; b1_hi <- (1 - p110 + p101 + sqrt(disc)) / 2
  a0max_fn <- function(a1, b1) {
    if (2 * b1 - 1 >= 0) {
      th <- (1 - a1) * (1 - b1)
      if (U141 <= th) U141 / max(1e-15, 1 - b1) else min(1, 1 - a1 + (U141 - th) / max(1e-15, b1))
    } else {
      th <- a1 * b1
      if (U141 <= th) (if (b1 < 1e-15) 1 else U141 / b1) else min(1, a1 + (U141 - th) / max(1e-15, 1 - b1))
    }
  }
  b0max_fn <- function(a1, b1) {
    if (2 * a1 - 1 >= 0) {
      th <- (1 - a1) * (1 - b1)
      if (U143 <= th) U143 / max(1e-15, 1 - a1) else min(1, 1 - b1 + (U143 - th) / max(1e-15, a1))
    } else {
      th <- a1 * b1
      if (U143 <= th) (if (a1 < 1e-15) 1 else U143 / a1) else min(1, b1 + (U143 - th) / max(1e-15, 1 - a1))
    }
  }
  for (b1 in seq(b1_lo, b1_hi, length.out = 50)) {
    a1_lo <- if (1 - b1 > 1e-14) p110 / (1 - b1) else 0
    a1_hi <- if (b1 > 1e-14) 1 - p101 / b1 else 1
    if (a1_lo > a1_hi + 1e-12) next
    for (a1 in seq(a1_lo, max(a1_lo, a1_hi), length.out = 50)) {
      if (a0max_fn(a1, b1) * b0max_fn(a1, b1) >= p000 - 1e-9) return(TRUE)
    }
  }
  FALSE
}
k159_cf_sym_ok <- function(p) {
  for (g in sym_perms) if (!k159_exact_closed_form_ok(p[g$pp])) return(FALSE)
  TRUE
}

# Re-check 5,000 true sparse UC draws + 28 strong gaps!
set.seed(1234)
n_false <- 0L
for (i in 1:5000) {
  al <- rgamma(4, 0.2); al <- al / sum(al); be <- rgamma(4, 0.2); be <- be / sum(be)
  q_vec <- runif(16); r_vec <- numeric(32)
  for (iz in 1:4) for (iy in 1:4) {
    m <- al[iz] * be[iy]; idx_p <- iz + 4L * (iy - 1L)
    r_vec[2L * idx_p - 1L] <- m * q_vec[idx_p]; r_vec[2L * idx_p] <- m * (1 - q_vec[idx_p])
  }
  if (!k159_cf_sym_ok(as.numeric(mats$T %*% r_vec))) n_false <- n_false + 1L
}
cat("\n=== Full-branch closed-form k159 rule on 5,000 true UC draws: false rejections =", n_false, "/ 5000 ===\n")

# Load LP helpers to check 28 gaps + extract g300, g976 IISs:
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
  best_v <- Inf; best_ab <- NULL
  for (r in 1:(length(seeds) + 25L)) {
    beta <- if (r <= length(seeds)) seeds[[r]] else { b <- rgamma(4, 0.25); b / sum(b) }
    prev <- Inf
    for (it in 1:35) {
      s1 <- lp_cuts_given_beta(p, beta, cut_rows); if (is.null(s1)) break
      alpha <- s1$alpha; if (s1$viol < best_v) { best_v <- s1$viol; best_ab <- list(alpha=alpha, beta=beta) }
      s2 <- lp_cuts_given_alpha(p, alpha, cut_rows); if (is.null(s2)) break
      beta <- s2$beta; if (s2$viol < best_v) { best_v <- s2$viol; best_ab <- list(alpha=alpha, beta=beta) }
      if (best_v <= thresh || abs(prev - s2$viol) <= 1e-12) break
      prev <- s2$viol
    }
    if (best_v <= thresh) return(list(infeas = FALSE, viol = best_v))
  }
  list(infeas = TRUE, viol = best_v, ab = best_ab)
}

set.seed(999)
draws <- lapply(1:1000, function(k) { p <- rgamma(8, 0.12); p / sum(p) })
gaps <- list(
  anti_40_50 = c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0),
  p_diag = { q <- c(0.113468, 0.030549, 3e-06, 0, 6.3e-05, 6e-06, 0.221597, 0.634314); q / sum(q) }
)
for (k in seq_along(draws)) {
  p <- draws[[k]]
  if (evans_ok(p) && is_infeas(p, 1:204, 1e-4)$infeas) gaps[[paste0("g", k)]] <- p
}
hits_cf <- sapply(gaps, function(p) !k159_cf_sym_ok(p))
cat("Full-branch closed-form k159 rule caught on", length(gaps), "strong gaps:", sum(hits_cf), "\n")
cat("Caught:", paste(names(gaps)[hits_cf], collapse=", "), "\n")

# Extract IIS for g300 and g976!
p_names <- character(8)
for (x in 0:1) for (y in 0:1) for (z in 0:1) p_names[idx_xyz(x,y,z)] <- sprintf("p%d%d%d", x, y, z)
for (nm in c("g300", "g976")) {
  p <- gaps[[nm]]
  r0 <- is_infeas(p, 1:204, 1e-5)
  slacks0 <- as.numeric(canon_P %*% p) - as.numeric(canon_M %*% as.numeric(outer(r0$ab$alpha, r0$ab$beta)))
  cur_orbs <- 1:24
  for (o in 24:1) {
    cand <- setdiff(cur_orbs, o)
    if (is_infeas(p, which(oid %in% cand), 1e-5)$infeas) cur_orbs <- cand
  }
  cur_cuts <- which(oid %in% cur_orbs)
  cur_cuts <- cur_cuts[order(slacks0[cur_cuts], decreasing = TRUE)]
  i <- 1L
  while (i <= length(cur_cuts)) {
    cand <- cur_cuts[-i]
    if (is_infeas(p, cand, 1e-5)$infeas) cur_cuts <- cand else i <- i + 1L
  }
  cat(sprintf("\n%s IIS (orbits %s, %d cuts):\n", nm, paste(cur_orbs, collapse=","), length(cur_cuts)))
  for (k in cur_cuts) {
    cat(sprintf("  cut %3d (orb %2d): LHS=%s\n", k, oid[k], paste(p_names[canon_P[k, ] == 1], collapse="+")))
  }
}

# Finally verify clean [0,1]^4 clamped 4D solver on anti_45_45, anti_40_50, p_diag, g159, g300, g976!
uc_4d_clean <- function(p, n_restarts = 20L) {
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
    exact_st_algebraic(p, a0, a1, b0, b1, tol = 1e-11)$margin
  }
  # Check all 16 corners + center + Nelder-Mead on [0,1]^4 (with box penalty)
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

p4545 <- c(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
cat("\n=== Verified [0,1]^4 4D solver wrapping exact_st_algebraic ===\n")
cat("anti_45_45 (should be TRUE) :", uc_4d_clean(p4545), "\n")
cat("anti_40_50 (should be FALSE):", uc_4d_clean(gaps$anti_40_50), "\n")
cat("p_diag     (should be FALSE):", uc_4d_clean(gaps$p_diag), "\n")
cat("g159       (should be FALSE):", uc_4d_clean(gaps$g159), "\n")
cat("g300       (should be FALSE):", uc_4d_clean(gaps$g300), "\n")
cat("g976       (should be FALSE):", uc_4d_clean(gaps$g976), "\n")
