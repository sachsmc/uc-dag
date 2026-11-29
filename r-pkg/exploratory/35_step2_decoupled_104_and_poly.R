# Step 2d:
# 1) Test exact coverage of the 9 decoupled orbits (104 cuts with zero s*t coupling)
#    across anti_40_50, p_diag, and all 28 Dirichlet(0.12) gaps!
# 2) Compute exact piecewise polynomial form of the Orbit-{1, 7} 5-cut IISs (k=159, k=247)
#    and test combined coverage of our 3 analytical IIS families ({1,24}, {1,7}, {1,15,17})!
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

# Build our 30-gap benchmark (anti_40_50, p_diag + strong gaps from seed 999)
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
cat("\n=== Benchmark size:", length(gaps), "strong gaps ===\n")

# Test 1: How many are caught by JUST the 9 decoupled orbits (104 cuts, zero s*t coupling)?
decoupled_orbs <- c(1, 5, 7, 9, 10, 11, 15, 16, 23)
rows_decoupled <- which(oid %in% decoupled_orbs)
caught_dec <- sapply(gaps, function(p) is_infeas(p, rows_decoupled, 1e-5))
cat(sprintf("9 decoupled orbits {1,5,7,9,10,11,15,16,23} (104 cuts): caught %d / %d\n",
            sum(caught_dec), length(gaps)))
cat("Missed by 104 decoupled cuts:", paste(names(gaps)[!caught_dec], collapse=", "), "\n")

# Test 2: Decoupled + Orbit 24 (106 cuts):
rows_dec24 <- which(oid %in% c(decoupled_orbs, 24))
caught_dec24 <- sapply(gaps, function(p) is_infeas(p, rows_dec24, 1e-5))
cat(sprintf("Decoupled + Orbit 24 (106 cuts): caught %d / %d\n",
            sum(caught_dec24), length(gaps)))
cat("Still missed:", paste(names(gaps)[!caught_dec24], collapse=", "), "\n")

# Test 3: Decoupled + Orbit 24 + Orbit 17 + Orbit 14 + Orbit 21 (126 cuts):
rows_sub3 <- which(oid %in% c(decoupled_orbs, 24, 17, 14, 21))
caught_sub3 <- sapply(gaps, function(p) is_infeas(p, rows_sub3, 1e-5))
cat(sprintf("Decoupled + {24, 17, 14, 21} (126 cuts): caught %d / %d\n",
            sum(caught_sub3), length(gaps)))

# Test 4: Closed-form polynomial test of the 16-symmetry orbit of {99, 127, 176, 141, 143} (k=159 IIS)!
# Recall the 5-cut condition in (a1, b1) is:
#   a1*(1-b1) >= p110, (1-a1)*b1 >= p101,
#   a0_max(a1, b1) * b0_max(a1, b1) >= p000!
# Let's check whether the SINGLE symmetric 5-cut family {1, 7} (16 symmetries of k=159's 5-cut IIS!)
# catches a large fraction of the 30 gaps!
k159_5cut <- function(p) {
  p000 <- p[idx_xyz(0L,0L,0L)]; p110 <- p[idx_xyz(1L,1L,0L)]; p101 <- p[idx_xyz(1L,0L,1L)]
  if (p000 < 1e-12) return(TRUE)
  U141 <- p000 + p[idx_xyz(0L,1L,0L)] + p[idx_xyz(1L,0L,0L)] + p[idx_xyz(1L,1L,1L)]
  U143 <- p000 + p[idx_xyz(0L,0L,1L)] + p[idx_xyz(1L,0L,0L)] + p[idx_xyz(1L,1L,1L)]
  disc <- (1 - p110 + p101)^2 - 4 * p101; if (disc < 0) return(FALSE)
  b1_lo <- (1 - p110 + p101 - sqrt(disc)) / 2; b1_hi <- (1 - p110 + p101 + sqrt(disc)) / 2
  eval_141 <- function(a0, a1, b1) { s <- if (2*b1-1 >= 0) max(0, a0+a1-1) else min(a0, a1); s*b1 + (a0-s)*(1-b1) }
  eval_143 <- function(b0, a1, b1) { t_v <- if (2*a1-1 >= 0) max(0, b0+b1-1) else min(b0, b1); t_v*a1 + (b0-t_v)*(1-a1) }
  for (b1 in seq(b1_lo + 1e-9, b1_hi - 1e-9, length.out = 50)) {
    a1_lo <- p110 / (1 - b1); a1_hi <- 1 - p101 / b1
    for (a1 in seq(a1_lo, a1_hi, length.out = 50)) {
      a0_max <- if (eval_141(1, a1, b1) <= U141) 1 else uniroot(function(x) eval_141(x, a1, b1) - U141, c(0, 1))$root
      b0_max <- if (eval_143(1, a1, b1) <= U143) 1 else uniroot(function(x) eval_143(x, a1, b1) - U143, c(0, 1))$root
      if (a0_max * b0_max >= p000 - 1e-8) return(TRUE)
    }
  }
  FALSE
}
k159_sym_ok <- function(p) {
  for (g in sym_perms) {
    if (!k159_5cut(p[g$pp])) return(FALSE)
  }
  TRUE
}
caught_k159_sym <- sapply(gaps, function(p) !k159_sym_ok(p))
cat(sprintf("\n16-symmetry orbit of single 5-cut {1, 7} formula (k=159 archetype): caught %d / %d\n",
            sum(caught_k159_sym), length(gaps)))
cat("Caught by k159-archetype:", paste(names(gaps)[caught_k159_sym], collapse=", "), "\n")
