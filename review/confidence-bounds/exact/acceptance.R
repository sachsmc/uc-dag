# Acceptance cases of card O1. Run from this directory with Rscript.
suppressMessages(pkgload::load_all("../../../r-pkg", quiet = TRUE))
pStar <- c(.36, .01, .09, .04, .04, .09, .01, .36); two <- c(.01, .01, .44, .04, .04, .44, .01, .01)
uni <- c(.25, .25, .25, 0, 0, 0, 0, .25); not_uc <- c(0, 0, .40, .05, .05, .50, 0, 0); vitA <- c(74, 0, 11514, 0, 34, 12, 2385, 9663)
valid <- function(proofs) all(vapply(proofs, function(p) uc_check_proof(p)$valid, NA))

# With "lr_finite" and "box" the region is larger, and -0.4 is not excluded.
cat("1. No effect in [-3/5, -2/5] for the two-interval example, n = 5000 (lr_finite: [-3/5, -21/50], box: [-3/5, -9/20])\n")
for (m in c("lr", "lr_chisq", "lr_finite", "box")) {
  r <- uc_confidence_region(round(5000 * two), method = m)
  t1 <- system.time(e <- .uc_region_exclude(r, gmp::as.bigq(c("-3/5", switch(m, lr_finite = "-21/50", box = "-9/20", "-2/5")))))[[3]]
  t2 <- system.time(k <- uc_check_proof(e$proof))[[3]]
  cat(sprintf("%-9s proved %s valid %s  nodes %d  leaves %d  rows %d  search %.1f s  replay %.1f s\n   residual >= %.4f, cut-off %.4f\n   %s\n",
              m, e$proved, k$valid, e$nodes, sum(vapply(e$proof$tree, `[[`, "", "type") != "split"), length(e$proof$rows$cell),
              t1, t2, as.numeric(k$residual_lb), as.numeric(k$cutoff), k$claim))
  if (m == "lr") proof <- e$proof
}

cat("\nTampered proofs (all must be FALSE)\n")
tamper <- function(lab, f) cat(sprintf("%-40s %s\n", lab, uc_check_proof(f(proof))$valid))
leaves <- which(vapply(proof$tree, `[[`, "", "type") == "dual")
tamper("intercept of a row raised", function(p) { p$rows$intercept[5] <- p$rows$intercept[5] + 1; p })
tamper("slope of a row changed", function(p) { p$rows$slope[5] <- p$rows$slope[5] * 2; p })
tamper("point of a tangent moved", function(p) { p$rows$at[5] <- p$rows$at[5] * 1.01; p })
tamper("cell of a row changed", function(p) { p$rows$cell[5] <- p$rows$cell[5] %% 8L + 1L; p })
tamper("leaf removed", function(p) { p$tree[[leaves[3]]] <- NULL; p })
tamper("leaf emptied", function(p) { p$tree[[leaves[3]]] <- list(type = "empty"); p })
tamper("leaf unreachable", function(p) { p$tree[[1]]$children[1] <- p$tree[[1]]$children[2]; p })
tamper("counts changed", function(p) { p$region$counts[1:2] <- p$region$counts[1:2] + c(1, -1); p })
tamper("counts halved", function(p) { p$region$counts <- p$region$counts / 2; p })
tamper("cut-off raised to 40", function(p) { p$region$cutoff <- gmp::as.bigq(40); p })
tamper("range widened to [-9/10, 1]", function(p) { p$ate_range <- gmp::as.bigq(c("-9/10", "1")); p })

cat("\n2. Proved and floating-point intervals, reference cases of card C2 (chi-square cut-off, gap_tol 0.001)\n")
run <- function(lab, x, ...) {
  t0 <- system.time(uc_ate_confint(round(x), ...))[[3]]
  t <- system.time(b <- uc_ate_confint(round(x), ..., exact = TRUE))[[3]]
  e <- b$exact
  num <- function(m) if (nrow(m)) paste(sprintf("%.4f", t(m)), collapse = " ") else "-"
  inside <- if (e$rejected) NA else e$interval[[1]] <= b$interval[[1]] && b$interval[[2]] <= e$interval[[2]]
  cat(sprintf("%-26s float [%8.5f, %8.5f] proved [%8.5f, %8.5f] contains %s wider by %.1e %.1e; gaps %s / %s; rejected %s; complete %s; %d proofs valid %s; %.1f s (float %.1f s)\n",
              lab, b$interval[1], b$interval[2], e$interval[1], e$interval[2], inside, b$interval[1] - e$interval[1],
              e$interval[2] - b$interval[2], num(b$gaps), num(e$gaps), e$rejected, e$complete, length(e$proofs), valid(e$proofs), t, t0))
  invisible(b)
}
ref <- function(...) run(..., region = "lr_chisq", gap_tol = 1e-3, grid_n = 0)
ref("pStar 200", 200 * pStar); ref("pStar 1000", 1000 * pStar); ref("pStar 10000", 1e4 * pStar)
ref("two intervals 200", 200 * two); ref("two intervals 1000", 1000 * two)
ref("uc_not_iv 200", 200 * uni); ref("uc_not_iv 1000", 1000 * uni); ref("vitamin A", vitA)
cat("\n3. Other cases, default settings\n")
for (m in c("lr", "lr_chisq", "lr_finite", "box")) run(paste("two intervals 5000", m), 5000 * two, region = m)
for (m in c("uc", "iv", "none")) for (r in c("lr", "box")) run(paste("pStar 1000", m, r), 1000 * pStar, model = m, region = r)
run("uc_not_iv 1000 iv", 1000 * uni, model = "iv"); run("not in UC 12000", 12000 * not_uc)
run("not in UC 14000", 14000 * not_uc); run("not in UC 20000", 20000 * not_uc); run("pStar 1e8", 1e8 * pStar, grid_n = 0)
run("50 0 0 0 0 0 50 0", c(50, 0, 0, 0, 0, 0, 50, 0)); run("one observation", c(1, 0, 0, 0, 0, 0, 0, 0))
run("two intervals 1000, 5 nodes", 1000 * two, max_nodes = 5)
cat("\n"); print(run("two intervals 5000", 5000 * two))
