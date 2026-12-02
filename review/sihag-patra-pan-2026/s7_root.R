source("witness.R")
src <- readLines("s3_quantum.R")
eval(parse(text = src[grep("^kr <-", src):(grep("^  out                                                         # SPP", src) + 1)]))
th_star <- readRDS("outputs/q.rds")$th_star
f <- function(deg) W_min(spp_to_uc(pQ(pi/4, pi/4, deg * pi / 180)))
r <- uniroot(f, c(39.5, 39.716), tol = 1e-12)$root
cat(sprintf("W_min = 0 at theta = %.8f deg; s60 = 0 at theta* = %.8f deg; W_min(theta*) = %.3g\n",
            r, th_star * 180 / pi, f(th_star * 180 / pi)))
for (deg in c(0, 1e-3, 0.1, 1)) cat(sprintf("theta=%g: W_min=%.3g\n", deg, f(deg)))
# W, W' (a<->c swap) along the family, and which relabelling attains the min
for (deg in c(10, 30, 39)) {
  p <- spp_to_uc(pQ(pi/4, pi/4, deg * pi / 180))
  v <- sapply(G64, function(g) W_spp(uc_to_spp(apply_p(p, g))))
  cat(sprintf("theta=%g: W(identity)=%.4g, min over 64 = %.4g, #images with W<0: %d\n", deg, v[1], min(v), sum(v < 0)))
}
