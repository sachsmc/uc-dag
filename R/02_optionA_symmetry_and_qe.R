# Orbit & structural analysis of the 204 mixed facets of the binary UC (p, M) polytope
suppressPackageStartupMessages({
  library(rcdd)
  library(lpSolve)
})

idx_xyz <- function(x, y, z) 1L + x + 2L * y + 4L * z
rf_pairs <- expand.grid(b0 = 0:1, b1 = 0:1) # 1:(0,0), 2:(1,0), 3:(0,1), 4:(1,1)

build_uc_matrices <- function() {
  T_mat <- matrix(0, nrow = 8, ncol = 32)
  S_mat <- matrix(0, nrow = 16, ncol = 32)
  col_idx <- 0L
  for (x in 0:1) {
    for (j in 1:4) {
      y_val <- if (x == 0L) rf_pairs$b0[j] else rf_pairs$b1[j]
      for (i in 1:4) {
        z_val <- if (x == 0L) rf_pairs$b0[i] else rf_pairs$b1[i]
        col_idx <- col_idx + 1L
        T_mat[idx_xyz(x, y_val, z_val), col_idx] <- 1
        S_mat[i + 4L * (j - 1L), col_idx] <- 1
      }
    }
  }
  list(T = T_mat, S = S_mat)
}
mats <- build_uc_matrices()

# Exact V-to-H via rcdd
V_mat <- t(rbind(mats$T, mats$S))
H <- scdd(makeV(d2q(V_mat)))
ineq_rows <- H$output[H$output[, 1] == "0", , drop = FALSE]
b_vec <- round(q2d(ineq_rows[, 2]))
P_mat <- round(q2d(ineq_rows[, 3:10]))
M_mat <- round(q2d(ineq_rows[, 11:26]))

# Keep only mixed inequalities (involving both P and M)
only_M <- apply(M_mat != 0, 1, any) & apply(P_mat == 0, 1, all)
only_p <- apply(P_mat != 0, 1, any) & apply(M_mat == 0, 1, all)
mixed_idx <- which(!only_M & !only_p)
cat("Total inequalities:", nrow(ineq_rows), "| only M:", sum(only_M),
    "| only p:", sum(only_p), "| mixed:", length(mixed_idx), "\n")

# Define the 16-element symmetry group on (p, M):
# Generators:
# gX: flip X -> 1-X (swaps bit 0 and bit 1 of rZ and rY)
# gY: flip Y -> 1-Y (flips both bits of rY)
# gZ: flip Z -> 1-Z (flips both bits of rZ)
# gYZ: swap Y <-> Z (transposes M!)
perm_p_from_xyz <- function(fx, fy, fz, swap_yz) {
  p <- integer(8)
  for (x in 0:1) for (y in 0:1) for (z in 0:1) {
    nx <- if (fx) 1L - x else x
    ny <- if (fy) 1L - y else y
    nz <- if (fz) 1L - z else z
    if (swap_yz) { tmp <- ny; ny <- nz; nz <- tmp }
    p[idx_xyz(x, y, z)] <- idx_xyz(nx, ny, nz)
  }
  p
}
perm_rf <- function(fx, flip_val) {
  p <- integer(4)
  for (i in 1:4) {
    b0 <- rf_pairs$b0[i]; b1 <- rf_pairs$b1[i]
    if (fx) { tmp <- b0; b0 <- b1; b1 <- tmp }
    if (flip_val) { b0 <- 1L - b0; b1 <- 1L - b1 }
    p[i] <- 1L + b0 + 2L * b1
  }
  p
}
perm_M_from <- function(fx, fy, fz, swap_yz) {
  pz <- perm_rf(fx, fz)
  py <- perm_rf(fx, fy)
  p <- integer(16)
  for (i in 1:4) for (j in 1:4) {
    ni <- if (swap_yz) py[j] else pz[i]
    nj <- if (swap_yz) pz[i] else py[j]
    p[i + 4L * (j - 1L)] <- ni + 4L * (nj - 1L)
  }
  p
}

sym_perms <- list()
for (fx in c(FALSE, TRUE)) for (fy in c(FALSE, TRUE)) for (fz in c(FALSE, TRUE)) for (sw in c(FALSE, TRUE)) {
  sym_perms[[length(sym_perms) + 1L]] <- list(
    pp = perm_p_from_xyz(fx, fy, fz, sw),
    pm = perm_M_from(fx, fy, fz, sw)
  )
}

# Canonicalize each mixed row (b + P*p + M*vec(M) >= 0) as a string key of its orbit
row_key <- function(b, pr, mr) paste(c(b, pr, mr), collapse = ",")
keys_all <- sapply(mixed_idx, function(r) row_key(b_vec[r], P_mat[r, ], M_mat[r, ]))

orbit_id <- integer(length(mixed_idx))
orbits <- list()
for (k in seq_along(mixed_idx)) {
  if (orbit_id[k] != 0L) next
  r <- mixed_idx[k]
  orb_members <- integer(0)
  for (g in sym_perms) {
    # When variables transform x' = perm(x), coeff vector permutes by inverse or forward:
    # sum_i c_i x_{perm(i)} = sum_j c_{perm^{-1}(j)} x_j
    pr_new <- P_mat[r, ][order(g$pp)]
    mr_new <- M_mat[r, ][order(g$pm)]
    k2 <- match(row_key(b_vec[r], pr_new, mr_new), keys_all)
    if (!is.na(k2)) orb_members <- c(orb_members, k2)
  }
  orb_members <- sort(unique(orb_members))
  oid <- length(orbits) + 1L
  orbit_id[orb_members] <- oid
  orbits[[oid]] <- orb_members
}

cat("\n=== Symmetry Orbits of the 204 Mixed (p, M) Inequalities ===\n")
cat("Number of orbits under 16-element (Z2^3 x S2) group:", length(orbits), "\n\n")

p_names <- character(8)
for (x in 0:1) for (y in 0:1) for (z in 0:1) p_names[idx_xyz(x,y,z)] <- sprintf("p%d%d%d", x, y, z)
rf_names <- c("00", "10", "01", "11") # z0z1 or y0y1

for (oid in seq_along(orbits)) {
  r <- mixed_idx[orbits[[oid]][1]]
  b <- b_vec[r]
  pr <- P_mat[r, ]
  mr <- M_mat[r, ]
  # Write as: sum (-P)*p <= b + sum M*vec(M)  (or if all pr >= 0, sum pr*p + sum mr*M + b >= 0)
  p_terms <- paste(sprintf("%+d*%s", pr[pr != 0], p_names[pr != 0]), collapse = " ")
  M_mat_44 <- matrix(mr, 4, 4)
  cat(sprintf("Orbit %2d (size %2d): b=%2d | %s + [M terms] >= 0\n",
              oid, length(orbits[[oid]]), b, p_terms))
  rownames(M_mat_44) <- paste0("z=", rf_names)
  colnames(M_mat_44) <- paste0("y=", rf_names)
  print(M_mat_44)
  cat("\n")
}

# Check which orbit(s) are violated by anti_40_50 and p_diag at their best (alpha, beta)
cat("=== Checking which orbits separate our gap witnesses ===\n")
# From Phase 1: best (alpha, beta) for anti_40_50 had alpha=(0.01,0.09,0.9,0), beta=(5/9,0,0,4/9)
check_orbits <- function(p, alpha, beta, label) {
  M_vec <- as.numeric(outer(alpha, beta))
  vals <- b_vec[mixed_idx] + as.numeric(P_mat[mixed_idx, ] %*% p) + as.numeric(M_mat[mixed_idx, ] %*% M_vec)
  cat(label, "- min slack:", min(vals), "| violated orbits:",
      paste(unique(orbit_id[vals < -1e-7]), collapse = ", "), "\n")
}
check_orbits(c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0),
             c(0.01, 0.09, 0.90, 0), c(5/9, 0, 0, 4/9), "anti_40_50")
p_diag <- c(0.113468, 0.030549, 3e-06, 0, 6.3e-05, 6e-06, 0.221597, 0.634314)
p_diag <- p_diag / sum(p_diag)
check_orbits(p_diag, c(0, 0.25871, 0.74109, 0.00019), c(0.11808, 0, 0.02601, 0.85591), "p_diag")
