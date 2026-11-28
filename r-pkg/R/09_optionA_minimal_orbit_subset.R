# Option A Step 7: Test which of the 24 cut orbits are genuinely active / essential
# when M = alpha * beta (not arbitrary M)
source("/home/micsac/Methods/uc-dag-hermes/r-pkg/R/04_optionA_canonical_orbits_and_2D.R")

# For each orbit id in 1..24, test whether dropping orbit `id` changes the feasibility
# of any of our 7 sparse Dirichlet(0.15) gap witnesses or anti_40_50!
# More directly: test a minimal set of orbits using softmax/gradient + Nelder-Mead
# or check which orbits are violated on random non-UC points when optimizing ONLY over the other orbits!

# Let's optimize (alpha, beta) to satisfy all orbits EXCEPT orbit `id` on our 7 gap witnesses + anti_40_50,
# and check if any single orbit is uniquely violated, OR test small orbit subsets!
set.seed(123)
gaps <- list(c(0, 0, 0.40, 0.05, 0.05, 0.50, 0, 0))
for (k in 1:300) {
  p <- rgamma(8, 0.15); p <- p / sum(p)
  if (evans_both(p)$ok) {
    res <- uc_altlp(p, n_restarts = 20L)
    if (res$min_l1 > 1e-6) gaps[[length(gaps) + 1L]] <- p
  }
}
cat("\nCollected gap witnesses (pass Evans, fail UC):", length(gaps), "\n")

softmax6 <- function(par) {
  a <- exp(c(0, par[1:3]) - max(c(0, par[1:3]))); a <- a / sum(a)
  b <- exp(c(0, par[4:6]) - max(c(0, par[4:6]))); b <- b / sum(b)
  list(alpha = a, beta = b)
}

min_viol_subset <- function(p, cut_rows, n_restarts = 20L) {
  best <- Inf
  obj <- function(par) {
    ab <- softmax6(par)
    M_vec <- as.numeric(outer(ab$alpha, ab$beta))
    max(as.numeric(canon_M[cut_rows, , drop=FALSE] %*% M_vec) -
        as.numeric(canon_P[cut_rows, , drop=FALSE] %*% p))
  }
  for (r in 1:n_restarts) {
    par0 <- if (r == 1) rep(0, 6) else rnorm(6, 0, 2)
    fit <- optim(par0, obj, method = "Nelder-Mead", control = list(maxit = 400))
    if (fit$value < best) best <- fit$value
    if (best <= 1e-8) break
  }
  best
}

# Check Orbit 1 (Evans single-cell) + Orbit 24 (P(Y=Z) / P(Y!=Z)) + Orbit 6 (XOR parity)
# vs Orbit 1 + Orbit 10 (rectangular cross-X) + Orbit 24 + Orbit 6!
subsets_to_test <- list(
  "Orbits {1} (Evans)" = which(oid %in% c(1)),
  "Orbits {1, 24}" = which(oid %in% c(1, 24)),
  "Orbits {1, 6, 24}" = which(oid %in% c(1, 6, 24)),
  "Orbits {1, 10, 6, 24}" = which(oid %in% c(1, 10, 6, 24)),
  "Orbits {1, 10, 14, 19, 21, 6, 24} (singletons + global)" = which(oid %in% c(1, 10, 14, 19, 21, 6, 24)),
  "All 24 orbits" = seq_len(nrow(canon_P))
)

for (nm in names(subsets_to_test)) {
  rows <- subsets_to_test[[nm]]
  n_rej <- 0L
  for (g in gaps) {
    v <- min_viol_subset(g, rows, n_restarts = 20L)
    if (v > 1e-5) n_rej <- n_rej + 1L
  }
  cat(sprintf("%-56s (%3d cuts): rejected %d / %d gap witnesses\n",
              nm, length(rows), n_rej, length(gaps)))
}
