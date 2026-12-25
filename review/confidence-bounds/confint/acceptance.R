suppressMessages(pkgload::load_all("../../../r-pkg", quiet = TRUE))
options(width = 100)
pStar <- c(.36, .01, .09, .04, .04, .09, .01, .36); two <- c(.01, .01, .44, .04, .04, .44, .01, .01)
uni <- c(.25, .25, .25, 0, 0, 0, 0, .25); not_uc <- c(0, 0, .40, .05, .05, .50, 0, 0); vitA <- c(74, 0, 11514, 0, 34, 12, 2385, 9663)
run <- function(lab, x, ...) {
  t <- system.time(b <- uc_ate_confint(round(x), ...))[[3]]
  cat(sprintf("%-28s %-14s [%7.4f, %7.4f]  complete %-5s gaps %-20s %5.1f s\n", lab, b$status, b$interval[1], b$interval[2], b$complete,
              if (nrow(b$gaps)) paste(sprintf("%.4f", t(b$gaps)), collapse = " ") else "-", t))
  invisible(b)
}
cat("Reference values (chi-square cut-off, gap_tol 0.001)\n")
ref <- function(lab, x, lo, hi) { b <- run(lab, x, region = "lr_chisq", gap_tol = 1e-3, grid_n = 0); cat("   difference", signif(b$interval - c(lo, hi), 2), "\n") }
ref("pStar 200", 200 * pStar, -.3185, .8910); ref("pStar 1000", 1000 * pStar, -.2501, .8445); ref("pStar 10000", 1e4 * pStar, -.2153, .8147)
ref("two intervals 200", 200 * two, -.9477, .0925); ref("two intervals 1000", 1000 * two, -.8980, .0473)
ref("uc_not_iv 200", 200 * uni, -.4159, .4159); ref("uc_not_iv 1000", 1000 * uni, -.2797, .2797); ref("vitamin A", vitA, -.5967, .4246)
cat("\nDefault settings\n")
for (r in c("lr", "lr_chisq", "lr_finite", "box")) for (n in c(1000, 5000)) run(paste("two intervals", n, r), n * two, region = r)
for (n in c(200, 1000)) for (m in c("none", "uc", "iv")) run(paste("pStar", n, m), n * pStar, model = m)
for (m in c("uc", "iv")) run(paste("uc_not_iv 1000", m), 1000 * uni, model = m)
for (n in c(10000, 12000, 14000, 20000)) run(paste("not in UC", n), n * not_uc)
run("not in UC 20000, no nodes", 20000 * not_uc, max_nodes = 0)
run("two intervals 1000, 5 nodes", 1000 * two, max_nodes = 5)
cat("\nPrinted output\n\n")
for (b in list(uc_ate_confint(5000 * two), uc_ate_confint(1000 * uni, model = "iv"), uc_ate_confint(1000 * two, max_nodes = 5))) { print(b); cat("\n----\n\n") }
