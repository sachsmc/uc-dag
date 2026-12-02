source("witness.R")
# ---------- quantum distribution, computed from scratch (Eqs. 10-13) ----------
kr <- function(...) Reduce(kronecker, list(...))
I2 <- diag(2); sx <- matrix(c(0,1,1,0), 2); sz <- diag(c(1,-1))
ket <- function(bits) { v <- numeric(2^length(bits)); v[sum(bits * 2^((length(bits)-1):0)) + 1] <- 1; v }
pQ <- function(ph1, ph2, th, chi = 0) {
  psi <- function(ph) sin(ph) * ket(c(0,1)) + cos(ph) * ket(c(1,0))
  st <- kronecker(psi(ph1), psi(ph2))                        # order A, B1, B2, C
  Pb <- list(tcrossprod(psi(th)), diag(4) - tcrossprod(psi(th)))   # b+ , b-
  WA <- list(sx, sz); WC <- list(cos(chi) * sx - sin(chi) * sz, sin(chi) * sx + cos(chi) * sz)
  out <- numeric(8)
  for (k in 1:8) {
    a <- spp_k$a[k]; b <- spp_k$b[k]; cc <- spp_k$c[k]
    PA <- (I2 + (1 - 2 * a) * WA[[b + 1]]) / 2; PC <- (I2 + (1 - 2 * cc) * WC[[b + 1]]) / 2
    Op <- kr(PA, Pb[[b + 1]], PC)
    out[k] <- as.numeric(t(st) %*% Op %*% st)
  }
  out                                                         # SPP order p1..p8
}
# cross-check against the paper's Eq. (14) at random angles
set.seed(1); mx <- 0
for (t in 1:50) {
  f1 <- runif(1, 0, pi/2); f2 <- runif(1, 0, pi/2); th <- runif(1, 0, pi/2); ch <- runif(1, 0, pi)
  q <- pQ(f1, f2, th, ch)
  e14 <- c()
  for (cs in c(1, -1)) e14 <- c(e14, .25 * (sin(f1)*sin(f2)*cos(th)*(cos(ch/2) + cs*sin(ch/2)) +
                                              cos(f1)*cos(f2)*sin(th)*(cs*cos(ch/2) - sin(ch/2)))^2)
  for (cs in c(1, -1)) e14 <- c(e14, .25 * (sin(f1)*sin(f2)*cos(th)*(cos(ch/2) + cs*sin(ch/2)) -
                                              cos(f1)*cos(f2)*sin(th)*(cs*cos(ch/2) - sin(ch/2)))^2)
  for (cs in c(1, -1)) e14 <- c(e14, sin(f1)^2/2 * (sin(f2)^2*sin(th)^2 + cos(f2)^2 - cs*(sin(f2)^2*sin(th)^2 - cos(f2)^2)*cos(ch)))
  for (cs in c(1, -1)) e14 <- c(e14, cos(f1)^2/2 * (sin(f2)^2 + cos(f2)^2*cos(th)^2 - cs*(sin(f2)^2 - cos(f2)^2*cos(th)^2)*cos(ch)))
  mx <- max(mx, abs(q - e14), abs(sum(q) - 1))
}
cat("max |our QM computation - Eq.(14)| over 50 random angle sets:", signif(mx, 3), "\n")

# ---------- SPP Eq. (A31): 4 x 60 deterministic model ----------
blk <- list(
  list(c(1, 2), list(1:15, c(1:7, 31:34, 46:49))),
  list(c(1, 2), list(16:30, c(16:22, 35:38, 50:53))),
  list(c(3, 4), list(c(1,2,3,8,9,12,13,31,32,39,40,46,47,54,55), c(1,4,6,8,10,12,14,31,33,39,43,46,48,54,58))),
  list(c(3, 4), list(c(16,17,18,23,24,27,28,35,36,41,42,50,51,56,57), c(16,19,21,23,25,27,29,35,37,41,44,50,52,56,59))),
  list(c(1, 3), list(31:45, c(4,5,10,11,19,20,25,26,33,34,37,38,43,44,45))),
  list(c(1, 3), list(46:60, c(6,7,14,15,21,22,29,30,48,49,52,53,58,59,60))),
  list(c(2, 4), list(c(8:11, 23:26, 39:45), c(2,5,9,11,17,20,24,26,32,34,36,38,40,42,45))),
  list(c(2, 4), list(c(12:15, 27:30, 54:60), c(3,7,13,15,18,22,28,30,47,49,51,53,55,57,60))))
A31 <- function(r, s) sapply(blk, function(b) r[b[[1]][1]] * sum(s[b[[2]][[1]]]) + r[b[[1]][2]] * sum(s[b[[2]][[2]]]))
# each (alpha_i, beta_j) must land in exactly one p_k
assign <- matrix(0, 4, 60)
for (k in 1:8) for (u in 1:2) { i <- blk[[k]][[1]][u]; assign[i, blk[[k]][[2]][[u]]] <- assign[i, blk[[k]][[2]][[u]]] + 1 }
cat("A31: every (alpha_i, beta_j) assigned exactly once:", all(assign == 1), "\n")
kmap <- sapply(1:60, function(j) sapply(1:4, function(i) {
  which(sapply(1:8, function(k) any(sapply(1:2, function(u) blk[[k]][[1]][u] == i && j %in% blk[[k]][[2]][[u]]))))
}))
# all valid deterministic (Bob, Charlie) strategies: b(alpha_i) in {+,-}, c(b+), c(b-)
valid <- list()
for (bb in 0:15) for (c0 in 0:1) for (c1 in 0:1) {
  bvec <- bitwAnd(bb, 2^(0:3)) > 0
  valid[[length(valid) + 1]] <- sapply(1:4, function(i) {
    b <- as.integer(bvec[i]); a <- if (b == 0) (if (i %in% c(1,2)) 0 else 1) else (if (i %in% c(1,3)) 0 else 1)
    cc <- if (b == 0) c0 else c1
    which(spp_k$a == a & spp_k$b == b & spp_k$c == cc) })
}
vkeys <- unique(sapply(valid, paste, collapse = ",")); akeys <- apply(kmap, 2, paste, collapse = ",")
cat("A31 strategies distinct:", length(unique(akeys)), " valid strategies:", length(vkeys),
    " same set:", setequal(akeys, vkeys), "\n")

# ---------- D2/D3: the I' = 2.603 classical point ----------
r3 <- c(0.3547877581726708, 0.2986424550347095, 0.1156290890606792, 0.2309406977319405)
s3 <- numeric(60); s3[c(15, 44, 45, 57)] <- c(0.3547900398312769, 0.4871611700694380, 0.0424219828669868, 0.1156268072322985)
D2 <- numeric(8); D2[c(1, 4, 5, 6, 7, 8)] <- c(0.12587516285373132, 0.12587516291500994, 0.24912483715224998,
                                               0.08204702483610336, 0.1679529752604303, 0.24912483698247523)
cat("D3 sums: r =", sum(r3), " s =", sum(s3), " max|A31(D3) - D2| =", signif(max(abs(A31(r3, s3) - D2)), 3), "\n")
mD2 <- uc_membership_check(spp_to_uc(D2 / sum(D2)))
cat("ucbinary verdict for D2:", mD2$status, "(", mD2$stage, ")\n")

# ---------- D1: explicit classical strategy for theta in [39.71, 45] deg ----------
D1 <- function(th) {
  c2 <- cos(2 * th); s2 <- sin(2 * th)
  r <- c(c2 + 1, 3 - c2, 3 - c2, c2 + 1) / 8
  s <- numeric(60)
  s[13] <- (1 - s2) / (2 * (3 - c2)); s[28] <- (1 - s2) / (2 * (1 + c2))
  s[34] <- (1 - c2) / (3 - c2); s[45] <- (1 + c2) / (2 * (3 - c2))
  s[15] <- (2 * s2 + 3 * c2 - c2^2 - 2) / ((3 - c2) * (1 + c2))
  s[57] <- (c2 + 2 * s2 - 1) / ((3 - c2) * (1 + c2))
  s[60] <- (c2^2 - 6 * c2 - 4 * s2 + 5) / (2 * (3 - c2) * (1 + c2))
  list(r = r, s = s)
}
th_star <- uniroot(function(t) { c2 <- cos(2*t); c2^2 - 6*c2 - 4*sin(2*t) + 5 }, c(30, 44) * pi / 180)$root
cat(sprintf("s60 = 0 at theta* = %.6f deg\n", th_star * 180 / pi))
for (deg in c(39.70, th_star * 180 / pi, 40, 42, 44, 45)) {
  z <- D1(deg * pi / 180)
  cat(sprintf("theta=%.4f: min weight %.3g, sum s %.12f, max|A31(D1) - pQ| = %.3g\n", deg,
              min(c(z$r, z$s)), sum(z$s), max(abs(A31(z$r, z$s) - pQ(pi/4, pi/4, deg*pi/180)))))
}
z0 <- list(r = c(.25, 0, .25, .5), s = replace(numeric(60), c(3, 28, 45), c(.25, .25, .5)))
cat("theta=0 strategy: max|A31 - pQ| =", signif(max(abs(A31(z0$r, z0$s) - pQ(pi/4, pi/4, 0))), 3), "\n")
saveRDS(list(th_star = th_star), "outputs/q.rds")
