source("witness.R")
ref <- "../../r-pkg/inst/extdata/reference/"
d <- merge(read.csv(file.path(ref, "dists.csv")), read.csv(file.path(ref, "classification.csv")), by = "name")
P <- as.matrix(d[, c("p000","p100","p010","p110","p001","p101","p011","p111")]); P <- P / rowSums(P)
k16 <- function(p) uc_k159_poly_check(p)$ok
k64 <- function(p) all(sapply(G64, function(g) uc_k159_poly_check(apply_p(p, g))$ok))
cr64 <- function(p) all(sapply(G64, function(g) { r <- uc_antidiag_cross_ratio_check(apply_p(p, g)); is.null(r$ok) || r$ok }))
nm <- d$status == "non_member"; mem <- !nm
a16 <- apply(P, 1, k16); a64 <- apply(P, 1, k64); c64 <- apply(P, 1, cr64)
wm <- apply(P, 1, W_min)
cat("k159 on non-members: rejected with 16 images:", sum(!a16[nm]), " with 64 images:", sum(!a64[nm]), "\n")
cat("k159 (64 images) false rejections on members:", sum(!a64[mem]), "\n")
cat("cross-ratio on non-members, 64 images:", sum(!c64[nm]), "\n")
cat("union of closed-form certificates on the 33 non-members (Evans, k159-64, cross-ratio-64, W-64):",
    sum(!a64[nm] | !c64[nm] | wm[nm] < 0), "\n")
