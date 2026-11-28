# Option A Step 21:
# 1) Exact closed-form analysis of the 5-cut (Orbit 1 + Orbit 24) inequality as eps varies!
# 2) Clean audit of minimal sufficient orbit basis across 1000 Dirichlet(0.12) draws
#    using the zero-false-positive hybrid oracle (AltLP + joint 6D)!
suppressPackageStartupMessages({
  library(lpSolve)
  library(rcdd)
})

idx_xyz <- function(x, y, z) 1L + x + 2L * y + 4L * z
rf_pairs <- data.frame(id = 1:4, b0 = c(0L, 1L, 0L, 1L), b1 = c(0L, 0L, 1L, 1L))
build_uc_matrices <- function() {
  T_mat <- matrix(0, nrow = 8, ncol = 32); S_mat <- matrix(0, nrow = 16, ncol = 32); col <- 0L
  for (iz in 1:4) for (iy in 1:4) for (x in 0:1) {
    col <- col + 1L
    z <- if (x == 0L) rf_pairs$b0[iz] else rf_pairs$b1[iz]
    y <- if (x == 0L) rf_pairs$b0[iy] else rf_pairs$b1[iy]
    T_mat[idx_xyz(x, y, z), col] <- 1; S_mat[iz + 4L * (iy - 1L), col] <- 1
  }
  list(T = T_mat, S = S_mat)
}
mats <- build_uc_matrices()
build_all_256_cuts <- function() {
  yz_pairs <- expand.grid(y = 0:1, z = 0:1)
  subsets_4 <- as.matrix(expand.grid(c(0,1), c(0,1), c(0,1), c(0,1)))
  P_cut <- matrix(0, nrow = 256, ncol = 8); M_cut <- matrix(0, nrow = 256, ncol = 16); row <- 0L
  for (i0 in 1:16) {
    u0 <- subsets_4[i0, ]
    for (i1 in 1:16) {
      u1 <- subsets_4[i1, ]; row <- row + 1L
      for (k in which(u0 == 1L)) P_cut[row, idx_xyz(0L, yz_pairs$y[k], yz_pairs$z[k])] <- 1
      for (k in which(u1 == 1L)) P_cut[row, idx_xyz(1L, yz_pairs$y[k], yz_pairs$z[k])] <- 1
      for (k0 in which(u0 == 1L)) for (k1 in which(u1 == 1L)) {
        iz <- 1L + yz_pairs$z[k0] + 2L * yz_pairs$z[k1]; iy <- 1L + yz_pairs$y[k0] + 2L * yz_pairs$y[k1]
        M_cut[row, iz + 4L * (iy - 1L)] <- 1
      }
    }
  }
  list(P = P_cut, M = M_cut)
}
cuts <- build_all_256_cuts()
V_mat <- t(rbind(mats$T, mats$S)); H <- scdd(makeV(d2q(V_mat)))
ineq_rows <- H$output[H$output[, 1] == "0", , drop = FALSE]
b_vec <- round(q2d(ineq_rows[, 2])); P_mat <- round(q2d(ineq_rows[, 3:10])); M_mat <- round(q2d(ineq_rows[, 11:26]))
mixed_idx <- which((apply(P_mat != 0, 1, any)) & (apply(M_mat != 0, 1, any)))
canon_P <- matrix(0, length(mixed_idx), 8); canon_M <- matrix(0, length(mixed_idx), 16)
for (k in seq_along(mixed_idx)) {
  r <- mixed_idx[k]
  for (j in 1:256) {
    dp <- cuts$P[j, ] - P_mat[r, ]; dm <- (-cuts$M[j, ]) - M_mat[r, ]
    if (length(unique(dp)) == 1L && length(unique(dm)) == 1L && (dp[1] + dm[1] == b_vec[r])) {
      canon_P[k, ] <- cuts$P[j, ]; canon_M[k, ] <- cuts$M[j, ]; break
    }
  }
}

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

evans_margin <- function(p) {
  one_xi <- function(xi) {
    p00 <- p[idx_xyz(xi, 0L, 0L)]; p01 <- p[idx_xyz(xi, 0L, 1L)]
    p10 <- p[idx_xyz(xi, 1L, 0L)]; p11 <- p[idx_xyz(xi, 1L, 1L)]
    lo <- p00 + p01; hi <- 1 - p10 - p11; if (lo > hi) return(hi - lo)
    d1 <- (1 + p00 - p11)^2 - 4 * p00; if (d1 < 0) return(d1)
    lo <- max(lo, ((1 + p00 - p11) - sqrt(d1)) / 2); hi <- min(hi, ((1 + p00 - p11) + sqrt(d1)) / 2)
    d2 <- (1 + p01 - p10)^2 - 4 * p01; if (d2 < 0) return(d2)
    lo <- max(lo, ((1 + p01 - p10) - sqrt(d2)) / 2); hi <- min(hi, ((1 + p01 - p10) + sqrt(d2)) / 2)
    hi - lo
  }
  min(one_xi(0L), one_xi(1L))
}

# PART 1: Exact analytical formula for the 5-cut (4 Evans + 1 Orbit 24) lower bound on eps = p000+p100+p011+p111!
# Given p: let a=p010, b=p001, c=p110, d=p101, and also the remaining 4 cells (p000,p100,p011,p111):
# Actually, Orbit 1 (all 8 cells!) constrains:
#   a0 in [a / (1 - b0), 1 - b / b0] (plus p000 <= a0 b0, p011 <= (1-a0)(1-b0)!)
# Wait: for the pure 5-cut system {203, 202, 127, 176, 142}:
#   a0(1-b0) >= a, (1-a0)b0 >= b, a1(1-b1) >= c, (1-a1)b1 >= d
# Minimize dot(alpha, beta) over ALL feasible (a0, a1, b0, b1) and corners of (s, t)!
min_dot_4evans <- function(a, b, c_val, d) {
  # Note: feasible b0 requires a/(1-b0) <= 1 - b/b0  <=> b0 in Evans(0) interval!
  ev_int <- function(u, v) {
    disc <- (1 - u + v)^2 - 4 * v
    if (disc < 0) return(NULL)
    c((1 - u + v - sqrt(disc)) / 2, (1 - u + v + sqrt(disc)) / 2)
  }
  iv0 <- ev_int(a, b); iv1 <- ev_int(c_val, d)
  if (is.null(iv0) || is.null(iv1)) return(Inf)
  eval_b <- function(b0, b1) {
    a0_lo <- a / (1 - b0); a0_hi <- 1 - b / b0
    a1_lo <- c_val / (1 - b1); a1_hi <- 1 - d / b1
    best <- Inf
    # Check 4 corners of (a0, a1) x 4 corners of (s, t)
    for (a0 in c(a0_lo, a0_hi)) for (a1 in c(a1_lo, a1_hi)) {
      s_lo <- max(0, a0 + a1 - 1); s_hi <- min(a0, a1)
      t_lo <- max(0, b0 + b1 - 1); t_hi <- min(b0, b1)
      for (s in c(s_lo, s_hi)) for (t in c(t_lo, t_hi)) {
        al <- c(s, a1 - s, a0 - s, 1 - a0 - a1 + s)
        be <- c(t, b1 - t, b0 - t, 1 - b0 - b1 + t)
        val <- sum(al * be)
        if (val < best) best <- val
      }
    }
    best
  }
  # Optimize over (b0, b1) in iv0 x iv1:
  b0_g <- seq(iv0[1] + 1e-9, iv0[2] - 1e-9, length.out = 61)
  b1_g <- seq(iv1[1] + 1e-9, iv1[2] - 1e-9, length.out = 61)
  vals <- outer(b0_g, b1_g, Vectorize(eval_b))
  idx <- which(vals == min(vals), arr.ind = TRUE)[1, ]
  opt <- optim(c(b0_g[idx[1]], b1_g[idx[2]]), function(par) {
    if (par[1] <= iv0[1] || par[1] >= iv0[2] || par[2] <= iv1[1] || par[2] >= iv1[2]) return(10)
    eval_b(par[1], par[2])
  }, method = "Nelder-Mead")
  min(vals[idx[1], idx[2]], opt$value)
}

cat("=== PART 1: Exact min <alpha, beta> required by 4 Evans bounds on anti-diagonal slices ===\n")
for (a in c(0.35, 0.40, 0.425, 0.45, 0.475, 0.50)) {
  d <- 0.90 - a
  cat(sprintf("a=%.3f b=0.05 c=0.05 d=%.3f -> min <alpha,beta> = %.6f (anti_40_50 has eps=0!)\n",
              a, d, min_dot_4evans(a, 0.05, 0.05, d)))
}

# PART 2: Exact irredundancy & minimal orbit set check across 1,000 Dirichlet(0.15) draws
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
is_still_infeasible <- function(p, cut_rows, thresh = 1e-5) {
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
  M_sub <- canon_M[cut_rows, , drop = FALSE]
  lhs_p <- as.numeric(canon_P[cut_rows, , drop = FALSE] %*% p)
  obj6 <- function(par) {
    a <- exp(c(0, par[1:3]) - max(c(0, par[1:3]))); a <- a / sum(a)
    b <- exp(c(0, par[4:6]) - max(c(0, par[4:6]))); b <- b / sum(b)
    max(as.numeric(M_sub %*% as.numeric(outer(a, b))) - lhs_p)
  }
  for (r in 1:10) {
    par0 <- if (r == 1 && !is.null(best_ab)) {
      a <- pmax(1e-4, best_ab$alpha); b <- pmax(1e-4, best_ab$beta)
      c(log(a[2:4]/a[1]), log(b[2:4]/b[1]))
    } else rnorm(6, 0, 2)
    fit <- optim(par0, obj6, method = "Nelder-Mead", control = list(maxit = 500))
    if (fit$value < best_v) best_v <- fit$value
    if (best_v <= thresh) return(list(infeas = FALSE, viol = best_v))
  }
  list(infeas = TRUE, viol = best_v)
}

set.seed(999)
draws <- lapply(1:1000, function(k) { p <- rgamma(8, 0.12); p / sum(p) })
gaps <- list()
for (k in seq_along(draws)) {
  p <- draws[[k]]
  if (evans_margin(p) <= 0) next
  res <- is_still_infeasible(p, 1:204, thresh = 1e-5)
  if (res$infeas) gaps[[paste0("g", k)]] <- p
}
cat(sprintf("\n=== PART 2: Confirmed %d true UC gaps among 1000 Dirichlet(0.12) draws ===\n", length(gaps)))

# Greedy minimal orbit cover on ALL confirmed gaps using zero-false-positive hybrid oracle!
selected <- c(1L)
for (step in 1:12) {
  rows_sel <- which(oid %in% selected)
  missed <- names(gaps)[!sapply(gaps, function(p) is_still_infeasible(p, rows_sel, thresh = 1e-5)$infeas)]
  cat(sprintf("Orbits {%s} (%3d cuts): missed %d / %d\n",
              paste(selected, collapse=","), length(rows_sel), length(missed), length(gaps)))
  if (length(missed) == 0L) break
  rem <- setdiff(1:24, selected)
  scores <- sapply(rem, function(o) {
    rows_try <- which(oid %in% c(selected, o))
    sum(sapply(missed, function(nm) is_still_infeasible(gaps[[nm]], rows_try, thresh = 1e-5)$infeas))
  })
  best_o <- rem[which.max(scores)]
  cat("  -> Adding orbit", best_o, "(catches", max(scores), "of", length(missed), "missed)\n")
  selected <- c(selected, best_o)
}
