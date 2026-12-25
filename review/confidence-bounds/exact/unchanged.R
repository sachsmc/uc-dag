# Compare a commit with the parent commit 8e1c740 (another checkout): version 1 proofs made by the old code
# must replay in the new code, and results without exact = TRUE must be identical.
# Rscript unchanged.R <r-pkg of the old checkout>
old <- commandArgs(TRUE)[1]; new <- normalizePath("../../../r-pkg")
file <- tempfile(fileext = ".rds")
work <- function(path, file) {
  suppressMessages(pkgload::load_all(path, quiet = TRUE))
  options(ucbinary.warn_exact_double = FALSE)
  q <- gmp::as.bigq
  p <- q(c("0", "0", "2/5", "1/20", "1/20", "1/2", "0", "0")); p45 <- q(c("0", "0", "9/20", "1/20", "1/20", "9/20", "0", "0"))
  flip <- q(c(9999, 9999, 89982001, 9998001, 9998001, 89982001, 9999, 9999)) / 200000000
  rows <- uc_build_cuts()$rows_relaxation_126
  proofs <- list(uc_certify(p, exact = TRUE, return_proof = TRUE)$proof,
                 uc_certify(p, "relaxation", rows, exact = TRUE, return_proof = TRUE)$proof,
                 uc_ate_gap_certify(p45, q("-7/10"), q("-1/10"), exact = TRUE, return_proof = TRUE)$certify$proof,
                 uc_ate_gap_certify(flip, q("-3/5"), q("-1/5"), exact = TRUE, max_nodes = 500, return_proof = TRUE)$certify$proof)
  strip <- function(b) { b$call <- NULL; unclass(b) }
  pStar <- c(72, 2, 18, 8, 8, 18, 2, 72)
  res <- list(replay = lapply(proofs, uc_check_proof), uc = strip(uc_ate_confint(5 * pStar, grid_n = 5)),
              iv = strip(uc_ate_confint(pStar, model = "iv")), none = strip(uc_ate_confint(pStar, model = "none")),
              box = strip(uc_ate_confint(pStar, region = "box", grid_n = 5)),
              reject = strip(uc_ate_confint(c(250, 250, 250, 0, 0, 0, 0, 250), model = "iv")),
              gap = strip(uc_ate_confint(c(0, 0, 4800, 600, 600, 6000, 0, 0), grid_n = 5, gap_tol = .02)),
              print = capture.output(print(uc_ate_confint(5 * pStar, grid_n = 5))),
              exported = getNamespaceExports("ucbinary")[order(getNamespaceExports("ucbinary"))])
  saveRDS(list(proofs = proofs, res = res), file)
}
f <- c(old = paste0(file, ".old"), new = paste0(file, ".new"))
script <- tempfile(fileext = ".R")
dump("work", script); cat("a <- commandArgs(TRUE); work(a[1], a[2])\n", file = script, append = TRUE)
for (v in c("old", "new")) stopifnot(system2("Rscript", c(script, get(v), f[[v]])) == 0)
o <- readRDS(f[["old"]]); n <- readRDS(f[["new"]])
suppressMessages(pkgload::load_all(new, quiet = TRUE))
cat("version of the old proofs:", vapply(o$proofs, function(p) p$version, 0L), " splits + leaves:", vapply(o$proofs, function(p) length(p$tree), 0L), "\n")
cat("old proofs replayed by the new code: valid", vapply(o$proofs, function(p) uc_check_proof(p)$valid, NA), "\n")
cat("same replay result as the old code:", identical(lapply(o$proofs, uc_check_proof), o$res$replay), "\n")
for (k in names(o$res)) cat(sprintf("%-9s identical %s\n", k, identical(o$res[[k]], n$res[[k]])))
