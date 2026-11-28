# Canonical cut-form symmetry orbits (normalizing mod sum(p)=1, sum(M)=1)
# plus exact 2D (s = alpha_00, t = beta_00) coupling analysis!

source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/01_phase1_exploration.R")

# Canonicalize the 204 mixed inequalities from rcdd by projecting onto the exact 256 cut forms!
# Wait: compare all 204 rcdd inequalities against the 256 cuts (P_cut * p >= M_cut * M)
# modulo the 2 equality rows (sum(p) = 1, sum(M) = 1)!
V_mat <- t(rbind(mats$T, mats$S))
H <- scdd(makeV(d2q(V_mat)))
ineq_rows <- H$output[H$output[, 1] == "0", , drop = FALSE]
b_vec <- round(q2d(ineq_rows[, 2]))
P_mat <- round(q2d(ineq_rows[, 3:10]))
M_mat <- round(q2d(ineq_rows[, 11:26]))
only_M <- apply(M_mat != 0, 1, any) & apply(P_mat == 0, 1, all)
only_p <- apply(P_mat != 0, 1, any) & apply(M_mat == 0, 1, all)
mixed_idx <- which(!only_M & !only_p)

# Normalize each mixed row to cut form: b_new = 0, p_coeff in {0, 1}, M_coeff in {0, -1}:
# Notice: if b == 0 and all P >= 0 and all M <= 0, it's ALREADY in cut form!
# If b == 1 and all P <= 0 and all M <= 0: add (sum(p) - 1) and subtract (sum(M) - 1)?
# Actually, let's check both ways:
# For any row (b, P, M), add c_p * (sum(p) - 1) + c_M * (sum(M) - 1) so that b_new = 0, min(P) = 0, max(M) = 0!
canon_P <- matrix(0, length(mixed_idx), 8)
canon_M <- matrix(0, length(mixed_idx), 16)
matched_cut <- integer(length(mixed_idx))
for (k in seq_along(mixed_idx)) {
  r <- mixed_idx[k]
  # Check which of the 256 cuts matches (b, P, M) mod (sum(p)=1, sum(M)=1)
  # Specifically, P_cut - P must be constant c_p, and -M_cut - M must be constant c_M with c_p + c_M = b!
  found <- NA_integer_
  for (j in 1:256) {
    dp <- cuts$P[j, ] - P_mat[r, ]
    dm <- (-cuts$M[j, ]) - M_mat[r, ]
    if (length(unique(dp)) == 1L && length(unique(dm)) == 1L && (dp[1] + dm[1] == b_vec[r])) {
      found <- j
      break
    }
  }
  matched_cut[k] <- found
  if (!is.na(found)) {
    canon_P[k, ] <- cuts$P[found, ]
    canon_M[k, ] <- cuts$M[found, ]
  }
}
cat("Matched all 204 mixed rcdd facets to exact cuts:", sum(!is.na(matched_cut)), "/", length(mixed_idx), "\n")
cat("Redundant cuts among the 256 (dropped by rcdd):", 256 - length(mixed_idx), "\n")
dropped <- setdiff(1:256, matched_cut)
cat("Breakdown of dropped cuts by (|U0|, |U1|):\n")
yz_pairs <- expand.grid(y = 0:1, z = 0:1)
subsets_4 <- as.matrix(expand.grid(c(0,1), c(0,1), c(0,1), c(0,1)))
drop_sizes <- sapply(dropped, function(j) {
  u0 <- subsets_4[(j - 1L) %/% 16L + 1L, ]
  u1 <- subsets_4[(j - 1L) %% 16L + 1L, ]
  sprintf("(%d,%d)", sum(u0), sum(u1))
})
print(table(drop_sizes))

# Now compute TRUE symmetry orbits on the 204 canonical cuts under the 16-element group!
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
  pz <- perm_rf(fx, fz); py <- perm_rf(fx, fy)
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

keys_canon <- sapply(1:nrow(canon_P), function(k) paste(c(canon_P[k, ], canon_M[k, ]), collapse = ","))
oid <- integer(nrow(canon_P))
orbs <- list()
for (k in 1:nrow(canon_P)) {
  if (oid[k] != 0L) next
  mems <- integer(0)
  for (g in sym_perms) {
    k2 <- match(paste(c(canon_P[k, ][order(g$pp)], canon_M[k, ][order(g$pm)]), collapse = ","), keys_canon)
    if (!is.na(k2)) mems <- c(mems, k2)
  }
  mems <- sort(unique(mems))
  id <- length(orbs) + 1L
  oid[mems] <- id
  orbs[[id]] <- mems
}
cat("\n=== TRUE Canonical Orbits of the 204 Cuts (mod sum(p)=1, sum(M)=1) ===\n")
cat("Number of true orbits:", length(orbs), "\n")
p_names <- character(8)
for (x in 0:1) for (y in 0:1) for (z in 0:1) p_names[idx_xyz(x,y,z)] <- sprintf("p%d%d%d", x, y, z)
rf_names <- c("00", "10", "01", "11")
for (id in seq_along(orbs)) {
  k <- orbs[[id]][1]
  j <- matched_cut[k]
  u0 <- subsets_4[(j - 1L) %/% 16L + 1L, ]
  u1 <- subsets_4[(j - 1L) %% 16L + 1L, ]
  cat(sprintf("Orbit %2d (size %2d) | |U0|=%d, |U1|=%d | LHS = %s\n",
              id, length(orbs[[id]]), sum(u0), sum(u1),
              paste(p_names[canon_P[k, ] == 1], collapse = " + ")))
  M44 <- matrix(canon_M[k, ], 4, 4)
  rownames(M44) <- paste0("z=", rf_names)
  colnames(M44) <- paste0("y=", rf_names)
  print(M44)
}
