# Run from the repository root with Rscript review/exact-face-baseline.R.
pkgload::load_all("r-pkg", quiet = TRUE)
q <- gmp::as.bigq
base <- q(c("0", "0", "9/20", "1/20", "1/20", "9/20", "0", "0"))
outside <- q(c("0", "0", "2/5", "1/20", "1/20", "1/2", "0", "0"))
near <- base
near[3] <- near[3] + q(2^-36)
near[6] <- near[6] - q(2^-36)
tables <- list(anti_45_45 = base, anti_40_50 = outside, near_anti_45_45 = near)

# Independent membership calculation on the positive part of this face.
face_membership <- function(p) {
  stopifnot(sum(p) == 1, all(p[c(1, 2, 7, 8)] == 0), all(p[3:6] > 0))
  if (p[3] * p[5] == p[4] * p[6]) "member" else "non_member"
}

# Rational B&B decisions on the same inputs. Its floating-point tolerance is
# only a search threshold. A missed decision is "unknown".
run_bnb <- function(p) {
  r <- uc_certify(p, exact = TRUE, require_exact_witness = TRUE, certificates = FALSE,
                  max_nodes = 250L, time_limit = 5, tol_prune = 1e-11, return_proof = TRUE)
  if (r$status == "non_member") stopifnot(uc_check_proof(r$proof)$valid)
  r
}

for (name in names(tables)) {
  p <- tables[[name]]
  baseline <- face_membership(p)
  elapsed <- system.time(result <- run_bnb(p))[["elapsed"]]
  stopifnot(result$status %in% c(baseline, "unknown"))
  cat(sprintf("%-18s  face %-10s  B&B %-10s  %3d nodes  %.2f s\n",
              name, baseline, result$status, result$budget$nodes, elapsed))
}
