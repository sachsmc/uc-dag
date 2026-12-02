source("witness.R")
src <- readLines("s3_quantum.R")
eval(parse(text = src[grep("^kr <-", src):(grep("^  out                                                         # SPP", src) + 1)]))
args <- commandArgs(TRUE)
degs <- as.numeric(strsplit(args[1], ",")[[1]])
ph1 <- if (length(args) > 1) as.numeric(args[2]) else 45
ph2 <- if (length(args) > 2) as.numeric(args[3]) else 45
for (deg in degs) {
  p <- spp_to_uc(pQ(ph1 * pi / 180, ph2 * pi / 180, deg * pi / 180))
  t0 <- proc.time()[[3]]
  mn <- if (length(args) > 3) as.integer(args[4]) else 20000L
  m <- uc_membership_check(p, n_restarts = 25L, max_nodes = mn, escalate_nodes = mn, escalate_time = 3000)
  cat(sprintf("phi1=%g phi2=%g theta=%9.5f | W_min=% .3e | F_max=%.6f | Evans ok=%s | k159 ok=%s | ucbinary: %-10s %-22s | %.0fs\n",
              ph1, ph2, deg, W_min(p), F_max(p), uc_evans_bounds(p)$ok, uc_k159_poly_check(p)$ok,
              m$status, m$stage, proc.time()[[3]] - t0))
}
