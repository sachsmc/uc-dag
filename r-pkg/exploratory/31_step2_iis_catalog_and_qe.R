# Step 2a:
# 1) Verify closed-form elimination of (s, t, a1, b1) for the d175 {1, 15, 17} 6-cut IIS!
# 2) Extract minimal IIS archetypes for Orbit 7 & other strong Dirichlet gaps!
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
  P_cut <- matrix(0, nrow = 256, ncol = 8); M_cut <- matrix(0, nrow = 256, ncol = 16)
  u0_str <- character(256); u1_str <- character(256); yz_lab <- c("00", "10", "01", "11"); row <- 0L
  for (i0 in 1:16) {
    u0 <- subsets_4[i0, ]
    for (i1 in 1:16) {
      u1 <- subsets_4[i1, ]; row <- row + 1L
      u0_str[row] <- paste(yz_lab[u0 == 1L], collapse=","); u1_str[row] <- paste(yz_lab[u1 == 1L], collapse=",")
      for (k in which(u0 == 1L)) P_cut[row, idx_xyz(0L, yz_pairs$y[k], yz_pairs$z[k])] <- 1
      for (k in which(u1 == 1L)) P_cut[row, idx_xyz(1L, yz_pairs$y[k], yz_pairs$z[k])] <- 1
      for (k0 in which(u0 == 1L)) for (k1 in which(u1 == 1L)) {
        iz <- 1L + yz_pairs$z[k0] + 2L * yz_pairs$z[k1]; iy <- 1L + yz_pairs$y[k0] + 2L * yz_pairs$y[k1]
        M_cut[row, iz + 4L * (iy - 1L)] <- 1
      }
    }
  }
  list(P = P_cut, M = M_cut, u0 = u0_str, u1 = u1_str)
}
cuts <- build_all_256_cuts()
V_mat <- t(rbind(mats$T, mats$S)); H <- scdd(makeV(d2q(V_mat)))
ineq_rows <- H$output[H$output[, 1] == "0", , drop = FALSE]
b_vec <- round(q2d(ineq_rows[, 2])); P_mat <- round(q2d(ineq_rows[, 3:10])); M_mat <- round(q2d(ineq_rows[, 11:26]))
mixed_idx <- which((apply(P_mat != 0, 1, any)) & (apply(M_mat != 0, 1, any)))
canon_P <- matrix(0, length(mixed_idx), 8); canon_M <- matrix(0, length(mixed_idx), 16)
matched_cut <- integer(length(mixed_idx))
for (k in seq_along(mixed_idx)) {
  r <- mixed_idx[k]
  for (j in 1:256) {
    dp <- cuts$P[j, ] - P_mat[r, ]; dm <- (-cuts$M[j, ]) - M_mat[r, ]
    if (length(unique(dp)) == 1L && length(unique(dm)) == 1L && (dp[1] + dm[1] == b_vec[r])) {
      matched_cut[k] <- j; canon_P[k, ] <- cuts$P[j, ]; canon_M[k, ] <- cuts$M[j, ]; break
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

# PART 1: Verify exact analytical elimination of (s, t, a1, b1) on d175's 6-cut IIS!
# Wait: for fixed (a0, b0) satisfying Evans(0): a0*(1-b0) >= p010, (1-a0)*b0 >= p001:
# Let U23 = p000 + p101 + p111, U43 = p000 + p110 + p111, U95 = p110 + p101 + p011 + p111.
# We need (a1, b1) in [0,1]^2 such that:
#   (1 - a1) * (1 - b1) >= p111
#   x := min(1 - a0, a1 - max(0, a0 - U23 / b0)) >= 0
#   y := min(1 - b0, b1 - max(0, b0 - U43 / a0)) >= 0
#   x * y >= (1 - a0) * (1 - b0) - U95!
# Notice to MAXIMIZE x * y subject to (1 - a1)(1 - b1) >= p111:
# Write u = 1 - a1, v = 1 - b1 with u*v >= p111, u, v in [0, 1].
# Then a1 = 1 - u, b1 = 1 - v, so:
#   x = min(1 - a0, 1 - u - s_min)   where s_min = max(0, a0 - U23/b0)
#   y = min(1 - b0, 1 - v - t_min)   where t_min = max(0, b0 - U43/a0)
# Notice x is maximized by taking u as small as possible, and y by taking v as small as possible,
# until x hits 1 - a0 (at u = 1 - s_min - (1-a0) = a0 - s_min) or u*v = p111!
# Specifically, with u*v = p111 (when p111 > 0), max(x*y) occurs by maximizing
# (1 - s_min - u) * (1 - t_min - p111/u) over u in [max(p111, a0 - s_min), 1 - s_min]
# (or capped at 1-a0 / 1-b0)!
# By AM-GM / calculus on (A - u)*(B - p111/u):
#   d/du [(A - u)(B - p111/u)] = -B + A*p111/u^2 = 0 => u* = sqrt(A * p111 / B)!
#   Max value of (A - u)*(B - p111/u) = (sqrt(A * B) - sqrt(p111))^2 !!
# WAIT A SECOND!! CHECK THAT FORMULA:
#   A = 1 - max(0, a0 - U23/b0) = min(1, 1 - a0 + U23/b0)
#   B = 1 - max(0, b0 - U43/a0) = min(1, 1 - b0 + U43/a0)
#   And if x*y <= (sqrt(A*B) - sqrt(p111))^2 AND x <= 1-a0 AND y <= 1-b0,
#   let's check on d175 directly!
set.seed(42); for (k in 1:175) d175 <- { p <- rgamma(8, 0.12); p / sum(p) }
p_names <- character(8)
for (x in 0:1) for (y in 0:1) for (z in 0:1) p_names[idx_xyz(x,y,z)] <- sprintf("p%d%d%d", x, y, z)
cat("=== d175 distribution ===\n")
print(setNames(round(d175, 5), p_names))

p010 <- d175[idx_xyz(0L,1L,0L)]; p001 <- d175[idx_xyz(0L,0L,1L)]; p111 <- d175[idx_xyz(1L,1L,1L)]
U23 <- d175[idx_xyz(0L,0L,0L)] + d175[idx_xyz(1L,0L,1L)] + p111
U43 <- d175[idx_xyz(0L,0L,0L)] + d175[idx_xyz(1L,1L,0L)] + p111
U95 <- d175[idx_xyz(1L,1L,0L)] + d175[idx_xyz(1L,0L,1L)] + d175[idx_xyz(0L,1L,1L)] + p111

# Check our exact analytical 2-variable (a0, b0) margin over Evans(0)!
ev_b0 <- function(u, v) {
  disc <- (1 - u + v)^2 - 4 * v; if (disc < 0) return(NULL)
  c((1 - u + v - sqrt(disc)) / 2, (1 - u + v + sqrt(disc)) / 2)
}
iv_b0 <- ev_b0(p010, p001)
best_d175 <- -Inf
for (b0 in seq(iv_b0[1] + 1e-9, iv_b0[2] - 1e-9, length.out = 200)) {
  a0_lo <- p010 / (1 - b0); a0_hi <- 1 - p001 / b0
  for (a0 in seq(a0_lo, a0_hi, length.out = 200)) {
    A <- min(1, 1 - a0 + U23 / b0)
    B <- min(1, 1 - b0 + U43 / a0)
    if (A * B < p111) next
    # Exact max of min(1-a0, A - u) * min(1-b0, B - v) s.t. u*v >= p111:
    # Unconstrained u* = sqrt(A * p111 / B), v* = sqrt(B * p111 / A)
    # Check if A - u* > 1 - a0 (i.e. u < a0 - s_min) or B - v* > 1 - b0:
    # Actually just evaluate 1D optimal u or analytical cases:
    # Case 1: u* = sqrt(A * p111 / B)
    us <- c(sqrt(A * p111 / B), max(p111, A - (1 - a0)), min(A, p111 / max(1e-15, B - (1 - b0))))
    us <- us[us >= p111 - 1e-12 & us <= 1 + 1e-12]
    max_xy <- -Inf
    for (u in us) {
      if (u <= 0) next
      v <- p111 / u
      if (v > 1) next
      x <- min(1 - a0, A - u)
      y <- min(1 - b0, B - v)
      if (x >= 0 && y >= 0) max_xy <- max(max_xy, x * y)
    }
    gap <- max_xy - ((1 - a0) * (1 - b0) - U95)
    if (gap > best_d175) best_d175 <- gap
  }
}
cat(sprintf("Analytical 2D (a0, b0) max margin for d175 6-cut IIS: %.6f (< 0 confirms infeasibility!)\n", best_d175))

# PART 2: Extract IIS for an Orbit-7 gap witness!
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
  M_sub <- canon_M[cut_rows, , drop = FALSE]; lhs_p <- as.numeric(canon_P[cut_rows, , drop = FALSE] %*% p)
  obj6 <- function(par) {
    a <- exp(c(0, par[1:3]) - max(c(0, par[1:3]))); a <- a / sum(a)
    b <- exp(c(0, par[4:6]) - max(c(0, par[4:6]))); b <- b / sum(b)
    max(as.numeric(M_sub %*% as.numeric(outer(a, b))) - lhs_p)
  }
  for (r in 1:10) {
    fit <- optim(rnorm(6, 0, 2), obj6, method = "Nelder-Mead", control = list(maxit = 500))
    if (fit$value < best_v) best_v <- fit$value
    if (best_v <= thresh) return(list(infeas = FALSE, viol = best_v))
  }
  list(infeas = TRUE, viol = best_v, ab = best_ab)
}

# Find first 5 strong Dirichlet gaps from seed 999 and extract minimal IIS for each!
set.seed(999)
draws <- lapply(1:250, function(k) { p <- rgamma(8, 0.12); p / sum(p) })
evans_ok <- function(p) {
  for (xi in 0:1) {
    p00 <- p[idx_xyz(xi,0L,0L)]; p01 <- p[idx_xyz(xi,0L,1L)]; p10 <- p[idx_xyz(xi,1L,0L)]; p11 <- p[idx_xyz(xi,1L,1L)]
    lo <- p00+p01; hi <- 1-p10-p11; d1 <- (1+p00-p11)^2-4*p00; d2 <- (1+p01-p10)^2-4*p01
    if (lo > hi || d1 < 0 || d2 < 0) return(FALSE)
    if (min(hi, ((1+p00-p11)+sqrt(d1))/2, ((1+p01-p10)+sqrt(d2))/2) <
        max(lo, ((1+p00-p11)-sqrt(d1))/2, ((1+p01-p10)-sqrt(d2))/2)) return(FALSE)
  }; TRUE
}

cat("\n=== Extracting IIS for first 5 strong Dirichlet gaps (e.g. Orbit 7 gaps) ===\n")
n_done <- 0L
for (k in seq_along(draws)) {
  if (n_done >= 5L) break
  p <- draws[[k]]
  if (!evans_ok(p)) next
  res0 <- is_still_infeasible(p, 1:204, thresh = 1e-4)
  if (!res0$infeas) next
  n_done <- n_done + 1L
  M0 <- as.numeric(outer(res0$ab$alpha, res0$ab$beta))
  slacks0 <- as.numeric(canon_P %*% p) - as.numeric(canon_M %*% M0)
  # Try keeping {1, 7} first!
  if (is_still_infeasible(p, which(oid %in% c(1, 7)), thresh = 1e-5)$infeas) {
    cur_orbs <- c(1, 7)
  } else {
    cur_orbs <- 1:24
    for (o in 24:1) {
      cand <- setdiff(cur_orbs, o)
      if (is_still_infeasible(p, which(oid %in% cand), thresh = 1e-5)$infeas) cur_orbs <- cand
    }
  }
  cur_cuts <- which(oid %in% cur_orbs)
  cur_cuts <- cur_cuts[order(slacks0[cur_cuts], decreasing = TRUE)]
  i <- 1L
  while (i <= length(cur_cuts)) {
    cand <- cur_cuts[-i]
    if (is_still_infeasible(p, cand, thresh = 1e-5)$infeas) cur_cuts <- cand else i <- i + 1L
  }
  res_f <- is_still_infeasible(p, cur_cuts, thresh = 1e-5)
  cat(sprintf("\nGap k=%d (full viol=%.5f) | orbits=(%s) | IIS size=%d (viol=%.5f):\n",
              k, res0$viol, paste(cur_orbs, collapse=","), length(cur_cuts), res_f$viol))
  for (c_id in cur_cuts) {
    j <- matched_cut[c_id]
    cat(sprintf("  cut %3d (orb %2d): LHS=%s | U0={%s} U1={%s}\n",
                c_id, oid[c_id], paste(p_names[canon_P[c_id, ] == 1], collapse="+"), cuts$u0[j], cuts$u1[j]))
  }
}
