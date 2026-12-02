source("common.R")
# SPP witness, Eq. (7): input in SPP order p1..p8
W_spp <- function(s) {
  R <- 1 - s[5] - s[8]; disc <- R^2 - 4 * s[5] * s[8]
  if (disc < -1e-13) return(-Inf)                 # F > 1: W not real, Lemma 1 violated
  D <- sqrt(max(0, disc)); M <- max(s[1], s[4]); m <- min(s[1], s[4])
  G <- s[2] + s[3] + s[6]
  2 * M * (R + D - 2 * s[7] - 2 * m) + G^2
}
W_min <- function(p) min(sapply(G64, function(g) W_spp(uc_to_spp(apply_p(p, g)))))
F_max <- function(p) max(sapply(G64, function(g) { s <- uc_to_spp(apply_p(p, g)); sqrt(s[5]) + sqrt(s[8]) }))
