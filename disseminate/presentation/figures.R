# Figures and numbers of the talk, from the package source, its certified caches and the pilot
# of the width study. Writes figures/*.pdf and numbers.tex (the macros quoted on the slides).
#   Rscript figures.R        (the tour figures and the movie come from tour-figures.R)
here <- dirname(normalizePath(sub("^--file=", "", grep("^--file=", commandArgs(), value = TRUE))))
pkg <- file.path(here, "..", "..", "r-pkg")
suppressMessages(pkgload::load_all(pkg, quiet = TRUE))
source(file.path(here, "palette.R"))
dir.create(file.path(here, "figures"), showWarnings = FALSE)
FONT <- "Noto Sans"
open_pdf <- function(name, w, h) cairo_pdf(file.path(here, "figures", name), width = w, height = h, family = FONT)
iv_of <- function(p) unlist(uc_balke_pearl_bounds(p)[c("ate_lo", "ate_hi")], use.names = FALSE)
manski_of <- function(p) unlist(uc_manski_ate_bounds(p)[c("ate_lo", "ate_hi")], use.names = FALSE)
evans_of <- function(p) unlist(uc_evans_ate_bounds(p)[c("ate_lo", "ate_hi")], use.names = FALSE)
num <- function(x, d = 2) sub("^-", "\u2212", formatC(x, format = "f", digits = d))

# Rows of labelled intervals on one effect axis. A row holds one or more pieces c(lo, hi).
intervals <- function(rows, xlim, digits = 2, truth = NULL, at = pretty(xlim), xlab = "Average treatment effect, P(Y(1)=1) \u2212 P(Y(0)=1)",
                      left = 13) {
  n <- length(rows)
  par(mar = c(4, left, if (is.null(truth)) .4 else 1.9, 1), mgp = c(2.6, .7, 0), cex.axis = 1.1, cex.lab = 1.15)
  plot(NA, xlim = xlim, ylim = c(.45, n + .55), axes = FALSE, xlab = xlab, ylab = "")
  axis(1, at = at)
  abline(v = 0, col = "grey75", lwd = 1.2)
  if (!is.null(truth)) { abline(v = truth$x, col = pal$truth, lwd = 2, lty = 3); mtext(truth$label, 3, .3, at = truth$x, col = pal$truth, cex = 1.1, font = 2) }
  for (k in seq_len(n)) {
    r <- rows[[k]]; y <- n - k + 1
    mtext(r$label, 2, .8, at = y, las = 1, cex = 1.15, col = r$col, font = 2)
    for (s in r$pieces) {
      if (diff(s) < 1e-9) points(s[1], y, pch = 19, cex = 2, col = r$col) else segments(s[1], y, s[2], y, lwd = 13, col = r$col, lend = 1)
      lab <- if (diff(s) < 1e-9) num(s[1], digits) else sprintf("[%s, %s]", num(s[1], digits), num(s[2], digits))
      text(mean(s), y + .33, lab, cex = 1.02, col = pal$ink)
    }
  }
}

# ---- p4545: exactly two effects (Lean: p4545_ate_iff) ------------------------------------
p4545 <- uc_dist(0, 0, .45, .05, .05, .45, 0, 0)
stopifnot(max(abs(iv_of(p4545) + .8)) < 1e-12)
open_pdf("two-points.pdf", 8.6, 3.2)
intervals(list(list(label = "Instrumental variable", col = pal$iv, pieces = list(c(-.8, -.8))),
               list(label = "Full confounding", col = pal$full, pieces = list(manski_of(p4545))),
               list(label = "Evans (2012) bounds", col = pal$evans, pieces = list(evans_of(p4545))),
               list(label = "Unrelated confounding", col = pal$uc, pieces = list(c(-.8, -.8), c(0, 0)))), c(-1, .3), digits = 1)
invisible(dev.off())

# ---- p*: the IV interval excludes the truth (Lean: pStar_inIVModelATE_iff, pStar_inUCModelATE_iff)
p_star <- uc_dist(.36, .01, .09, .04, .04, .09, .01, .36)
stopifnot(max(abs(iv_of(p_star) - c(.44, .64))) < 1e-12, max(abs(manski_of(p_star) - c(-.2, .8))) < 1e-12)
open_pdf("iv-misses.pdf", 8.6, 2.35)
intervals(list(list(label = "Instrumental variable", col = pal$iv, pieces = list(c(.44, .64))),
               list(label = "Unrelated confounding", col = pal$uc, pieces = list(c(-.2, .8)))), c(-.4, 1),
          truth = list(x = 0, label = "true effect: 0"))
invisible(dev.off())

# ---- vitamin A trial (numerics/vitamin-a.csv, from numerics/vitamin-a.R) -------------------
vit <- read.csv(file.path(here, "numerics", "vitamin-a.csv"))
v <- function(m) unlist(vit[vit$model == m, c("lo", "hi")], use.names = FALSE)
p_vit <- c(74, 0, 11514, 0, 34, 12, 2385, 9663) / 23682
stopifnot(max(abs(v("iv") - iv_of(p_vit))) < 1e-6, max(abs(v("manski") - manski_of(p_vit))) < 1e-6)
open_pdf("vitamin-a.pdf", 8.6, 2.75)
intervals(list(list(label = "Instrumental variable", col = pal$iv, pieces = list(v("iv"))),
               list(label = "Unrelated confounding", col = pal$uc, pieces = list(v("uc_outer"))),
               list(label = "Full confounding", col = pal$full, pieces = list(v("manski")))), c(-.7, .5), digits = 3,
          xlab = "Effect of vitamin A on 12-month survival (risk difference)")
invisible(dev.off())

# ---- the path p_w (certified cache of the ate-bounds vignette) --------------------------------
fam <- readRDS(file.path(pkg, "inst", "extdata", "uc_ate_family.rds"))
th <- 1 / 60
ends <- function(w) { u <- 100 * w; cbind(-(36 + u) / (45 - u), -(4 - u) / (5 - u), -u / (5 - u), u / (45 - u)) }
stopifnot(all(fam$grid$inner_ok), max(abs(ends(.01) - c(-37 / 44, -3 / 4, -1 / 4, 1 / 44))) < 1e-12)
open_pdf("two-intervals.pdf", 7.2, 3.9)
par(mar = c(4, 4.4, .6, .6), mgp = c(2.6, .7, 0), cex.axis = 1.05, cex.lab = 1.15, las = 1)
plot(NA, xlim = c(0, 2), ylim = c(-.92, .12), xaxs = "i", bty = "n", xlab = "Mass moved into each empty cell (%)", ylab = "Average treatment effect")
abline(h = 0, col = "grey75")
band <- function(w, lo, hi) polygon(100 * c(w, rev(w)), c(lo, rev(hi)), col = tint(pal$uc, .55), border = pal$uc)
w1 <- seq(0, th, length.out = 200); e1 <- ends(w1); w2 <- seq(th, .02, length.out = 50); e2 <- ends(w2)
band(w1, e1[, 1], e1[, 2]); band(w1, e1[, 3], e1[, 4]); band(w2, e2[, 1], e2[, 4])
points(c(0, 0), c(-.8, 0), pch = 19, cex = 1.5, col = pal$uc, xpd = NA)
g <- fam$grid; two <- g$n_pieces == 2
points(100 * rep(g$w, 2), c(g$lo1, g$hi1), pch = 21, bg = "white", col = pal$ink, cex = .8, xpd = NA)
points(100 * rep(g$w[two], 2), c(g$lo2[two], g$hi2[two]), pch = 21, bg = "white", col = pal$ink, cex = .8, xpd = NA)
text(.75, -.5, "impossible effects", cex = 1.15, col = pal$ink, font = 2)
invisible(dev.off())

# ---- pilot of the width study --------------------------------------------------------------------
pilot <- readRDS(file.path(here, "numerics", "width-pilot.rds"))
d <- pilot$d
d$uc <- d$hi_out - d$lo_out
model <- d$cfg > 0                                                 # drawn from a UC model, so a member
use <- model | is.finite(d$lo_in) | is.finite(d$hi_in)             # otherwise a witness is needed
stopifnot(all(is.na(d$ev_lo[!use])), !anyNA(d$uc[use]))             # every law left out fails Evans's condition
key <- function(shape, kernel) which(pilot$cfg$shape == shape & pilot$cfg$kernel == kernel)
scen <- list(
  list(id = 0, label = "Any distribution\nthat fits the model"),
  list(id = key(1, "uniform"), label = "Treatment weakly\ntied to types"),
  list(id = key(1, "determ"), label = "Treatment decided\nby types"),
  list(id = key(.2, "determ"), label = "Decided by types,\na few types dominate"))
open_pdf("widths.pdf", 8.6, 3.75)
par(mar = c(4, 12, .3, 7.4), mgp = c(2.6, .7, 0), cex.axis = 1.1, cex.lab = 1.15)
plot(NA, xlim = c(0, 1), ylim = c(.5, 4.62), axes = FALSE, xlab = "Width of the bounds on the average treatment effect", ylab = "")
axis(1); abline(v = 1, col = pal$full, lwd = 3)
set.seed(1)
wstat <- list()
for (k in 1:4) {
  z <- d[use & d$cfg == scen[[k]]$id, ]; y <- 5 - k
  points(z$uc, y + runif(nrow(z), -.24, .24), pch = 16, cex = .75, col = grDevices::adjustcolor(pal$uc, .45))
  segments(median(z$uc), y - .34, median(z$uc), y + .34, lwd = 4, col = pal$ink)
  mtext(scen[[k]]$label, 2, .8, at = y, las = 1, cex = 1.05, col = pal$ink)
  mtext(sprintf("median %.2f", median(z$uc)), 4, .5, at = y, las = 1, cex = 1.05, col = pal$ink, font = 2)
  wstat[[k]] <- c(n = nrow(z), med = median(z$uc), lt75 = mean(z$uc < .75), min = min(z$uc), sign = mean(z$lo_out > 0 | z$hi_out < 0))
}
invisible(dev.off())

m <- d[model, ]; fits <- !is.na(m$bp_lo)
miss <- fits & (m$ate < m$bp_lo - 1e-9 | m$ate > m$bp_hi + 1e-9)
by <- tapply(miss[fits], m$cfg[fits], mean)
stopifnot(!any(m$ate < m$lo_out - 1e-9 | m$ate > m$hi_out + 1e-9))   # the UC bounds always contain the truth
pct <- function(x) sprintf("%.0f\\%%", 100 * x)
macro <- function(name, value) sprintf("\\newcommand{\\%s}{%s}", name, value)

# ---- confidence sets (examples of the confidence-bounds vignette, default region), ends rounded outwards
ex <- readRDS(file.path(pkg, "inst", "extdata", "uc_confint_examples.rds"))
sim <- readRDS(file.path(pkg, "inst", "extdata", "uc_confint_simulation.rds"))$summary
sim <- sim[sim$method == "lr" & sim$law != "rare_cells", ]
set_tex <- function(b) {
  stopifnot(b$status == "ok", b$complete, b$region$method == "lr", b$level == .95)
  lo <- floor(round(1000 * b$set[, 1], 4)) / 1000; hi <- ceiling(round(1000 * b$set[, 2], 4)) / 1000
  paste0("$", paste(sprintf("[%.3f,\\,%.3f]", lo, hi), collapse = "\\cup"), "$")
}
stopifnot(set_tex(ex$pstar$uc) == set_tex(ex$pstar$none), nrow(ex$two[["1000"]]$gaps) == 0, nrow(ex$two[["5000"]]$gaps) == 1)
ci <- c(macro("CiStarUC", set_tex(ex$pstar$uc)), macro("CiStarIV", set_tex(ex$pstar$iv)),
        macro("CiTwoSmall", set_tex(ex$two[["1000"]])), macro("CiTwoLarge", set_tex(ex$two[["5000"]])),
        macro("CiCutoff", sprintf("%.1f", ex$pstar$uc$region$critical_value)),
        macro("CiCoverLow", sprintf("%.1f\\%%", 100 * min(sim$cov_pieces))), macro("CiSettings", nrow(sim)))
stat <- do.call(rbind, wstat)
writeLines(c("% Generated by figures.R. Do not edit.",
  macro("PilotModelN", format(nrow(m), big.mark = "{,}")), macro("PilotFitN", format(sum(fits), big.mark = "{,}")),
  macro("PilotFitPct", pct(mean(fits))), macro("PilotMissN", sum(miss)), macro("PilotMissPct", pct(sum(miss) / sum(fits))),
  macro("PilotMissLo", pct(min(by))), macro("PilotMissHi", pct(max(by))),
  macro("PilotUnfinished", sum(!d$done[use])), macro("PilotUsed", format(sum(use), big.mark = "{,}")),
  macro("WAnyN", stat[1, "n"]), macro("WAnyMed", sprintf("%.2f", stat[1, "med"])), macro("WAnyNarrow", pct(stat[1, "lt75"])),
  macro("WWeakMed", sprintf("%.2f", stat[2, "med"])), macro("WWeakNarrow", pct(stat[2, "lt75"])),
  macro("WStrongMed", sprintf("%.2f", stat[3, "med"])), macro("WStrongNarrow", pct(stat[3, "lt75"])),
  macro("WSparseMed", sprintf("%.2f", stat[4, "med"])), macro("WSparseNarrow", pct(stat[4, "lt75"])),
  macro("WSignLo", pct(min(stat[, "sign"]))), macro("WSignHi", pct(max(stat[, "sign"]))), ci), file.path(here, "numbers.tex"))
print(round(stat, 3)); cat(readLines(file.path(here, "numbers.tex")), sep = "\n")
print(rbind(evans4545 = evans_of(p4545), manski4545 = manski_of(p4545), iv4545 = iv_of(p4545)))
