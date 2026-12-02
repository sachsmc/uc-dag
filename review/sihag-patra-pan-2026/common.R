# Shared helpers: map Sihag-Patra-Pan (SPP, arXiv 2612.00261) notation to ucbinary.
suppressMessages(pkgload::load_all("../../r-pkg", quiet = TRUE))

# SPP: Bob = X (b+ <-> x=0, b- <-> x=1); Alice = Z (a+ <-> z=0); Charlie = Y (c+ <-> y=0).
# SPP p1..p8 (Eq. C8) -> ucbinary index uc_idx(x, y, z)
spp_k <- data.frame(
  k = 1:8,
  a = c(0, 0, 1, 1, 0, 0, 1, 1),   # 0 = a+, 1 = a-
  b = c(0, 0, 0, 0, 1, 1, 1, 1),   # 0 = b+, 1 = b-
  c = c(0, 1, 0, 1, 0, 1, 0, 1)    # 0 = c+, 1 = c-
)
spp_k$idx <- uc_idx(spp_k$b, spp_k$c, spp_k$a)
# SPP alpha_i / beta_j (Eqs. A7, C5) -> ucbinary response-type id 1 + r(0) + 2 r(1)
#   alpha1 = (a+,a+) -> (0,0) -> 1 ; alpha2 = (a+,a-) -> (0,1) -> 3
#   alpha3 = (a-,a+) -> (1,0) -> 2 ; alpha4 = (a-,a-) -> (1,1) -> 4
spp_type <- c(1L, 3L, 2L, 4L)
# Table II index sets
I_k <- list(c(1,2), c(1,2), c(3,4), c(3,4), c(1,3), c(1,3), c(2,4), c(2,4))
J_k <- list(c(1,2), c(3,4), c(1,2), c(3,4), c(1,3), c(2,4), c(1,3), c(2,4))

# p in SPP order (p1..p8) -> ucbinary vector
spp_to_uc <- function(pk) { p <- numeric(8); p[spp_k$idx] <- pk; p }
uc_to_spp <- function(p) p[spp_k$idx]

# ---- full relabeling group (order 64) on (x, y, z) and on response types --------------
# generator on cell (x,y,z); response types handled through their (r(0), r(1)) values
make_elem <- function(fx, fy0, fy1, fz0, fz1, sw) {
  # action on p: new cell of (x, y, z)
  pp <- integer(8)
  for (x in 0:1) for (y in 0:1) for (z in 0:1) {
    ny <- if ((x == 0 && fy0) || (x == 1 && fy1)) 1 - y else y
    nz <- if ((x == 0 && fz0) || (x == 1 && fz1)) 1 - z else z
    nx <- if (fx) 1 - x else x
    if (sw) { t <- ny; ny <- nz; nz <- t }
    pp[uc_idx(x, y, z)] <- uc_idx(nx, ny, nz)
  }
  # action on a response type r = (r0, r1) of Z (fl0/fl1 flips per arm)
  act_rf <- function(id, f0, f1) {
    r0 <- (id - 1) %% 2; r1 <- (id - 1) %/% 2
    if (f0) r0 <- 1 - r0
    if (f1) r1 <- 1 - r1
    if (fx) { t <- r0; r0 <- r1; r1 <- t }
    1 + r0 + 2 * r1
  }
  pm <- integer(16)
  for (iz in 1:4) for (iy in 1:4) {
    nz <- act_rf(iz, fz0, fz1); ny <- act_rf(iy, fy0, fy1)
    if (sw) { t <- nz; nz <- ny; ny <- t }
    pm[iz + 4 * (iy - 1)] <- nz + 4 * (ny - 1)
  }
  list(pp = pp, pm = pm, label = sprintf("fx%d fy%d%d fz%d%d sw%d", fx, fy0, fy1, fz0, fz1, sw))
}
G64 <- list()
for (fx in 0:1) for (fy0 in 0:1) for (fy1 in 0:1) for (fz0 in 0:1) for (fz1 in 0:1) for (sw in 0:1)
  G64[[length(G64) + 1]] <- make_elem(fx, fy0, fy1, fz0, fz1, sw)
# image of a distribution under g: q[pp[c]] = p[c]
apply_p <- function(p, g) { q <- numeric(8); q[g$pp] <- p; q }
apply_cut <- function(Prow, Mrow, g) {
  P2 <- numeric(8); P2[g$pp] <- Prow
  M2 <- numeric(16); M2[g$pm] <- Mrow
  list(P = P2, M = M2)
}
key <- function(P, M) paste(c(P, M), collapse = "")

# ---- forward map of the UC model: p = sum alpha_iz beta_iy [x | iz,iy] -------------
uc_forward <- function(alpha, beta, q0) {
  # q0[iz + 4(iy-1)] = P(X = 0 | types)
  rf <- .uc_rf_pairs(); p <- numeric(8)
  for (iz in 1:4) for (iy in 1:4) {
    w <- alpha[iz] * beta[iy]; c0 <- q0[iz + 4 * (iy - 1)]
    p[uc_idx(0, rf$b0[iy], rf$b0[iz])] <- p[uc_idx(0, rf$b0[iy], rf$b0[iz])] + w * c0
    p[uc_idx(1, rf$b1[iy], rf$b1[iz])] <- p[uc_idx(1, rf$b1[iy], rf$b1[iz])] + w * (1 - c0)
  }
  p
}
