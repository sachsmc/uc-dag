if (nzchar(Sys.getenv("UC_MODULE"))) source(Sys.getenv("UC_MODULE")) else pkgload::load_all("../../r-pkg", quiet = TRUE)
cuts <- uc_build_cuts()
P <- cuts$P; M <- cuts$M
cat("rows:", nrow(P), " zero rows (unmatched facets):", sum(rowSums(abs(P)) == 0 & rowSums(abs(M)) == 0), "\n")
keys <- apply(cbind(P, M), 1, paste, collapse = ",")
cat("distinct cuts:", length(unique(keys)), "\n")
cat("orbit sizes:\n"); print(table(cuts$orbit))
cat("D0 by orbit:\n"); print(tapply(cuts$D0, cuts$orbit, function(v) paste(sort(unique(v)), collapse="/")))
# Orbit 1 composition
o1 <- which(cuts$orbit == 1)
cat("Orbit 1 rows:", o1, "\n")
for (k in o1) cat(k, ": P=", paste(P[k,], collapse=""), " |M|=", sum(M[k,]), "\n")
# Decoupling check: for the 104 'decoupled' cuts, is B0*C0 == 0 identically?
v_st <- c(1, -1, -1, 1)
set.seed(1)
bad <- integer(0)
for (rep in 1:200) {
  a0 <- runif(1); a1 <- runif(1); b0 <- runif(1); b1 <- runif(1)
  al0 <- c(0, a1, a0, 1 - a0 - a1); be0 <- c(0, b1, b0, 1 - b0 - b1)
  B0 <- as.numeric(M %*% as.numeric(outer(v_st, be0)))
  C0 <- as.numeric(M %*% as.numeric(outer(al0, v_st)))
  D0 <- as.numeric(M %*% as.numeric(outer(v_st, v_st)))
  idx <- cuts$rows_decoupled_104
  bad <- union(bad, idx[abs(B0[idx]) > 1e-12 & abs(C0[idx]) > 1e-12])
}
cat("decoupled-104 cuts with BOTH s and t terms (not separable):", length(bad), "\n")
if (length(bad)) { cat("  orbits:", sort(unique(cuts$orbit[bad])), "\n") }
cat("all D0==0 rows equal decoupled set?", setequal(which(cuts$D0 == 0), cuts$rows_decoupled_104), "\n")

# Redundancy check: each of the 256 Hall cuts is implied by the 204 facets + simplex (general M)
library(lpSolve)
rf <- data.frame(b0 = c(0,1,0,1), b1 = c(0,0,1,1))
yz <- expand.grid(y = 0:1, z = 0:1)
sub4 <- as.matrix(expand.grid(0:1, 0:1, 0:1, 0:1))
P256 <- matrix(0, 256, 8); M256 <- matrix(0, 256, 16); r <- 0
for (i0 in 1:16) for (i1 in 1:16) {
  r <- r + 1; u0 <- sub4[i0,]; u1 <- sub4[i1,]
  for (k in which(u0 == 1)) P256[r, uc_idx(0, yz$y[k], yz$z[k])] <- 1
  for (k in which(u1 == 1)) P256[r, uc_idx(1, yz$y[k], yz$z[k])] <- 1
  for (k0 in which(u0 == 1)) for (k1 in which(u1 == 1)) {
    iz <- 1 + yz$z[k0] + 2 * yz$z[k1]; iy <- 1 + yz$y[k0] + 2 * yz$y[k1]
    M256[r, iz + 4 * (iy - 1)] <- 1
  }
}
# every 204 cut is one of the 256
k256 <- apply(cbind(P256, M256), 1, paste, collapse = ",")
cat("all 204 in the 256 list:", all(keys %in% k256), "\n")
# LP: vars (p[8], M[16]) >= 0, sum p = 1, sum M = 1, 204 cuts M.m - P.p <= 0. maximize M256_j.m - P256_j.p
con <- rbind(cbind(-P, M), c(rep(1, 8), rep(0, 16)), c(rep(0, 8), rep(1, 16)))
dir <- c(rep("<=", 204), "=", "=")
rhs <- c(rep(0, 204), 1, 1)
mx <- sapply(1:256, function(j) lp("max", c(-P256[j,], M256[j,]), con, dir, rhs)$objval)
cat("max violation of any 256-cut under 204 facets + simplex:", max(mx), "\n")
# Converse: drop each of the 204, is it implied by the others? (irredundancy)
irr <- sapply(1:204, function(j) {
  cj <- rbind(cbind(-P[-j,], M[-j,]), c(rep(1, 8), rep(0, 16)), c(rep(0, 8), rep(1, 16)))
  lp("max", c(-P[j,], M[j,]), cj, c(rep("<=", 203), "=", "="), c(rep(0, 203), 1, 1))$objval
})
cat("min over 204 facets of max violation when dropped (should be >0):", min(irr), "\n")
