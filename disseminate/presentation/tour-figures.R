# Slides' views of the probability tour: figures/tour-diagonal.pdf, figures/tour-frames.png
# and grand-tour.mp4.
#
# The geometry, seed and path of planes come from ../probability-tour/probability-tour.R,
# so frame k here is frame k of the interactive page (probability-tour.html).
#
#   Rscript tour-figures.R             stills
#   Rscript tour-figures.R --movie     stills and movie (needs ffmpeg; TOUR_JOBS workers)

args <- commandArgs(trailingOnly = TRUE)
here <- dirname(normalizePath(sub("^--file=", "", grep("^--file=", commandArgs(), value = TRUE))))
source(file.path(here, "..", "probability-tour", "probability-tour.R"))
source(file.path(here, "palette.R"))
dir.create(file.path(here, "figures"), showWarnings = FALSE)

data <- probability_tour_data()
probability_check(data)
titles <- c("Instrumental variable", "Unrelated confounding", "Full confounding")
cols <- c(pal$iv, pal$uc, pal$full)

# Generators of every fixed-alpha polytope of the UC mesh, as 8-cell laws. A linear
# projection of the polytope is the convex hull of its projected generators.
fiber_laws <- function(fiber) {
  laws <- lapply(data$uc$maps, function(map) {
    t(apply(map, 1, function(cells) as.numeric(crossprod(fiber$alpha, diag(8)[cells, , drop = FALSE]))))
  })
  crossing <- lapply(fiber$pairs, function(pair) {
    lo <- unique(laws[[1 + pair[1]]]); hi <- unique(laws[[1 + pair[2]]])
    (1 - pair[3]) * lo[rep(seq_len(nrow(lo)), each = nrow(hi)), , drop = FALSE] +
      pair[3] * hi[rep(seq_len(nrow(hi)), nrow(lo)), , drop = FALSE]
  })
  unique(do.call(rbind, c(laws[1 + fiber$on], crossing)))
}
fibers <- lapply(data$uc$fibers, fiber_laws)

hull <- function(xy) xy[chull(xy), , drop = FALSE]

panel <- function(model, basis, lim = 0.62) {
  plot(NA, xlim = c(-lim, lim), ylim = c(-lim, lim), asp = 1, axes = FALSE, xlab = "", ylab = "")
  iv <- hull(data$iv %*% basis)
  if (model == 1) polygon(iv, col = tint(pal$iv, .30), border = pal$iv, lwd = 2)
  if (model == 2) {
    # Opaque light fill: the union of the overlapping polytopes gets one even tint.
    for (laws in fibers) polygon(hull(laws %*% basis), col = tint(pal$uc, .38), border = tint(pal$uc, .38), lwd = .4)
  }
  if (model == 3) {
    corners <- data$unrestricted %*% basis
    polygon(hull(corners), col = tint(pal$full, .30), border = pal$full, lwd = 2)
    points(corners, pch = 21, bg = "white", col = pal$full, cex = .8)
  }
  if (model > 1) polygon(iv, border = pal$iv, lty = 2, lwd = 1.6)
}

# ---- diagonal view: exact shapes, in probability units ------------------------------
cairo_pdf(file.path(here, "figures", "tour-diagonal.pdf"), width = 9.6, height = 3.55, family = "Noto Sans")
par(mfrow = c(1, 3), mar = c(4.1, 4.3, 2.2, .6), cex.axis = 1.15, cex.lab = 1.3, cex.main = 1.45, las = 1, mgp = c(2.9, .7, 0))
region <- list(rbind(c(0, 0), c(0, .5), c(.5, 0)), data$diagonal_region, rbind(c(0, 0), c(0, .5), c(.5, .5), c(.5, 0)))
for (m in 1:3) {
  plot(NA, xlim = c(0, .53), ylim = c(0, .53), asp = 1, bty = "n", main = titles[m], col.main = cols[m],
       xlab = "P(X=0, Y=0, Z=0)", ylab = "P(X=0, Y=1, Z=1)", xaxt = "n", yaxt = "n")
  axis(1, at = c(0, .25, .5)); axis(2, at = c(0, .25, .5))
  polygon(region[[m]], col = tint(cols[m], .30), border = cols[m], lwd = 2.4)
  if (m > 1) segments(0, .5, .5, 0, col = pal$iv, lty = 2, lwd = 1.8)
}
invisible(dev.off())

# ---- four planes of the grand tour ---------------------------------------------------
# The views are chosen to show the difference: in each quarter of the path, the plane where the
# UC shadow exceeds the IV shadow most, relative to the IV shadow (measured on a grid).
inside <- function(xy, poly) {                       # poly convex, in chull() order (clockwise)
  nxt <- poly[c(seq_len(nrow(poly))[-1], 1), , drop = FALSE]
  ok <- rep(TRUE, nrow(xy))
  for (i in seq_len(nrow(poly))) {
    e <- nxt[i, ] - poly[i, ]
    ok <- ok & (e[1] * (xy[, 2] - poly[i, 2]) - e[2] * (xy[, 1] - poly[i, 1]) <= 1e-12)
  }
  ok
}
excess <- function(k, n = 90) {
  basis <- data$bases[[k]]
  g <- seq(-.62, .62, length.out = n); xy <- as.matrix(expand.grid(g, g))
  iv <- inside(xy, hull(data$iv %*% basis)); left <- xy[!iv, , drop = FALSE]; uc <- logical(nrow(left))
  for (laws in fibers) { todo <- which(!uc); uc[todo] <- inside(left[todo, , drop = FALSE], hull(laws %*% basis)) }
  sum(uc) / sum(iv)
}
candidates <- seq(1, length(data$bases), by = 6)
gain <- unlist(parallel::mclapply(candidates, excess, mc.cores = as.integer(Sys.getenv("TOUR_JOBS", "4"))))
quarter <- cut(candidates, 4, labels = FALSE)
stills <- vapply(1:4, function(q) candidates[quarter == q][which.max(gain[quarter == q])], 0)
message(sprintf("UC shadow beyond the IV shadow: median %.1f%%, max %.1f%%; stills at frames %s (%s%%)", 100 * median(gain),
                100 * max(gain), paste(stills, collapse = ", "), paste(sprintf("%.0f", 100 * gain[match(stills, candidates)]), collapse = ", ")))
png(file.path(here, "figures", "tour-frames.png"), width = 9.6, height = 4.9, units = "in", res = 260, type = "cairo", family = "Noto Sans")
layout(matrix(1:15, 3, 5, byrow = TRUE), widths = c(.72, 1, 1, 1, 1))
par(mar = rep(.1, 4))
for (m in 1:3) {
  plot.new(); text(1, .5, sub(" ", "\n", titles[m]), adj = 1, cex = 1.5, col = cols[m], font = 2)
  for (k in stills) panel(m, data$bases[[k]], .56)
}
invisible(dev.off())

# ---- movie -----------------------------------------------------------------------------
if ("--movie" %in% args) {
  scratch <- tempfile("tour"); dir.create(scratch)
  frame <- function(k) {
    png(file.path(scratch, sprintf("f%04d.png", k)), width = 1920, height = 760, res = 150, type = "cairo", family = "Noto Sans")
    on.exit(dev.off())
    par(mfrow = c(1, 3), mar = c(.4, .4, 2.6, .4), cex.main = 1.7)
    for (m in 1:3) { panel(m, data$bases[[k]]); title(titles[m], col.main = cols[m]) }
    NULL
  }
  jobs <- as.integer(Sys.getenv("TOUR_JOBS", "4"))
  invisible(parallel::mclapply(seq_along(data$bases), frame, mc.cores = jobs))
  stopifnot(length(list.files(scratch, "png$")) == length(data$bases))
  status <- system2("ffmpeg", c("-y", "-loglevel", "error", "-framerate", "24", "-i", file.path(scratch, "f%04d.png"),
                                "-c:v", "libx264", "-pix_fmt", "yuv420p", "-crf", "20", file.path(here, "grand-tour.mp4")))
  stopifnot(status == 0)
  message(sprintf("Wrote grand-tour.mp4: %d frames, %.0f s.", length(data$bases), length(data$bases) / 24))
}
