source("witness.R")
ref <- "../../r-pkg/inst/extdata/reference/"
d <- read.csv(file.path(ref, "dists.csv")); cl <- read.csv(file.path(ref, "classification.csv"))
d <- merge(d, cl, by = "name")
P <- as.matrix(d[, c("p000","p100","p010","p110","p001","p101","p011","p111")])
P <- P / rowSums(P)

cat("=== A. Validity of W >= 0 (all 64 relabelings) on UC members ===\n")
wm <- apply(P, 1, W_min)
mem <- d$status == "member"
cat("reference members:", sum(mem), " min W_min =", signif(min(wm[mem]), 4),
    " any W_min < -1e-12:", any(wm[mem] < -1e-12), "\n")
bm <- read.csv(file.path(ref, "boundary_members.csv"))
Pb <- as.matrix(bm[, paste0("c", 0:7)]); Pb <- Pb / rowSums(Pb)
wb <- apply(Pb, 1, W_min)
cat("near-boundary members:", nrow(Pb), " min W_min =", signif(min(wb), 4), "\n")
set.seed(11)
for (sh in c(0.05, 0.2, 1, 5)) {
  sm <- uc_sample_true(5000, alpha_shape = sh)
  w <- sapply(sm, function(z) W_min(z$p))
  cat(sprintf("uc_sample_true(5000, shape=%.2f): min W_min = %.3g, #W_min<-1e-12 = %d, #W_min==0 (|.|<1e-12) = %d\n",
              sh, min(w), sum(w < -1e-12), sum(abs(w) < 1e-12)))
}
# deterministic-kernel draws (q in {0,1}) with sparse alpha, beta: boundary-heavy
set.seed(12); wdet <- replicate(20000, {
  al <- prop.table(rgamma(4, .1) + 1e-300); be <- prop.table(rgamma(4, .1) + 1e-300)
  W_min(uc_forward(al, be, rbinom(16, 1, .5))) })
cat("20000 deterministic-kernel draws: min W_min =", signif(min(wdet), 4), "\n")

cat("\n=== B. Adversarial minimisation of W over the UC parameterisation ===\n")
sm <- function(v) { e <- exp(v - max(v)); e / sum(e) }
obj <- function(th) {
  p <- uc_forward(sm(th[1:4]), sm(th[5:8]), plogis(th[9:24]))
  W_spp(uc_to_spp(p))
}
set.seed(13); best <- Inf
for (r in 1:300) {
  th <- rnorm(24, sd = 3)
  o <- optim(th, obj, method = "Nelder-Mead", control = list(maxit = 4000))
  o <- optim(o$par, obj, method = "BFGS", control = list(maxit = 500))
  if (o$value < best) best <- o$value
}
cat("min of W over 300 multistart local searches (base labelling):", signif(best, 4), "\n")

cat("\n=== C. Detection power on certified non-members ===\n")
nm <- d$status == "non_member"
ev <- apply(P, 1, function(p) uc_evans_bounds(p)$ok)
k159 <- apply(P, 1, function(p) uc_k159_poly_check(p)$ok)
cr <- apply(P, 1, function(p) { r <- uc_antidiag_cross_ratio_check(p); if (is.null(r$ok)) TRUE else r$ok })
out <- data.frame(name = d$name[nm], W_min = signif(wm[nm], 3), F_max = signif(apply(P[nm, , drop = FALSE], 1, F_max), 4),
                  evans_ok = ev[nm], k159_ok = k159[nm], crossratio_ok = cr[nm])
print(out, row.names = FALSE)
cat(sprintf("non-members: %d; detected by W (W_min<0 or not real): %d; by Evans: %d; by k159: %d; by cross-ratio: %d\n",
            sum(nm), sum(wm[nm] < 0), sum(!ev[nm]), sum(!k159[nm]), sum(!cr[nm])))

cat("\n=== D. W versus Evans 4.2 on random Dirichlet(0.3) distributions ===\n")
set.seed(14); Q <- t(replicate(20000, prop.table(rgamma(8, 0.3))))
wq <- apply(Q, 1, W_min); eq <- apply(Q, 1, function(p) uc_evans_bounds(p)$ok)
print(table(W_detects = wq < 0, Evans_rejects = !eq))
saveRDS(list(Q = Q, wq = wq, eq = eq), "outputs/dirichlet.rds")
