# Shared fixtures for the fast suite. Reference values: review/independent/reference/
# in the source repository (copies of the files used here are in inst/extdata/reference/).

expect_uc <- function(cond, msg) expect_true(isTRUE(cond), label = msg)

uc_p4545 <- function() uc_dist(0, 0, 0.45, 0.05, 0.05, 0.45, 0, 0)
uc_pk159 <- function() uc_dist(1/50, 0, 0, 1/40, 0, 3/5, 71/200, 0)

# The 1000 Dirichlet(0.12) benchmark draws of the characterization vignette.
uc_benchmark_draws <- function() {
  set.seed(999)
  lapply(1:1000, function(k) { p <- rgamma(8, 0.12); p / sum(p) })
}

# Distribution induced by response-type distributions al, be and kernel qx = P(X = 0 | rz, ry).
gen_uc <- function(al, be, qx) {
  rf <- .uc_rf_pairs()
  p <- numeric(8)
  for (rz in 1:4) for (ry in 1:4) {
    m <- al[rz] * be[ry]
    p[uc_idx(0, rf$b0[ry], rf$b0[rz])] <- p[uc_idx(0, rf$b0[ry], rf$b0[rz])] + qx[rz, ry] * m
    p[uc_idx(1, rf$b1[ry], rf$b1[rz])] <- p[uc_idx(1, rf$b1[ry], rf$b1[rz])] + (1 - qx[rz, ry]) * m
  }
  p
}
